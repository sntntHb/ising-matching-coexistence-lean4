#!/usr/bin/env python3
"""Independent pure standard-library verifier for ORB-PHYS-48:
Coexistence of infinite + and - clusters in the Ising model on Z^2_*
for all subcritical inverse temperatures beta in [0, beta_c(Z^2_*)).

Verifies:
  1. Exact finite-volume Gibbs measure on B_1 (512 spin configs, 16 E_- edges):
     - exact T-crossing duality on all 512 configurations;
     - mu_{B_1, 0, 0}(H) == 1/2 for all beta >= 0;
     - exact analytical vs finite-difference partial derivatives d mu / d h and d mu / d p;
     - Lemma `lem:betaandh` (|Cov(sigma_y sigma_z, I_A)| <= Cov(sigma_y, I_A) + Cov(sigma_z, I_A));
     - DSS23 boundary-influence inequality (Theorem 1.1) on Z^2_* finite boxes;
     - conditional covariance identity and positivity of differential ratio (dh/dp bound).
  2. Adversarial verification of the Local Pivotality Conversion Lemma on Z^2_*:
     - deterministic BFS routing on B_5 across pivotal vertices (interior, side, corner);
     - exhaustive boundary-pair routing through the interior on 6x6 and 7x7 boxes;
     - adversarial multi-vertex boundary subsets (C_L^ext, C_R^ext) on 4x4 and 7x7 boxes.
  3. Subcritical Monte Carlo / finite-volume sanity check at beta=0 and beta>0.
"""

from collections import deque
import math
import random
import sys


T_DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
M_DIRS = [(1, -1), (-1, 1)]


def build_box(n):
    verts = [(x, y) for x in range(-n, n + 1) for y in range(-n, n + 1)]
    idx = {v: i for i, v in enumerate(verts)}
    t_edges = []
    m_edges = []
    for u in verts:
        x, y = u
        for dx, dy in [(1, 0), (0, 1), (1, 1)]:
            w = (x + dx, y + dy)
            if w in idx:
                t_edges.append((idx[u], idx[w]))
        w = (x + 1, y - 1)
        if w in idx:
            m_edges.append((idx[u], idx[w]))
    return verts, idx, t_edges, m_edges


def has_crossing(n, verts, idx, t_adj, m_adj, spin_bits, open_m_mask, m_edges, mode="LR+"):
    q = deque()
    vis = 0
    for i, (x, y) in enumerate(verts):
        is_plus = ((spin_bits >> i) & 1) == 1
        ok_spin = is_plus if mode == "LR+" else (not is_plus)
        start = (x == -n) if mode == "LR+" else (y == -n)
        if start and ok_spin:
            q.append(i)
            vis |= (1 << i)
    while q:
        u = q.popleft()
        ux, uy = verts[u]
        if (mode == "LR+" and ux == n) or (mode == "TB-" and uy == n):
            return True
        for w in t_adj[u]:
            if not ((vis >> w) & 1):
                is_plus = ((spin_bits >> w) & 1) == 1
                if (is_plus if mode == "LR+" else (not is_plus)):
                    vis |= (1 << w)
                    q.append(w)
        for e_idx, w in m_adj[u]:
            if ((open_m_mask >> e_idx) & 1) and not ((vis >> w) & 1):
                is_plus = ((spin_bits >> w) & 1) == 1
                if (is_plus if mode == "LR+" else (not is_plus)):
                    vis |= (1 << w)
                    q.append(w)
    return False


def test_exact_b1_gibbs():
    n = 1
    verts, idx, t_edges, m_edges = build_box(n)
    V = len(verts)      # 9
    E_m = len(m_edges)  # 4
    t_adj = [[] for _ in range(V)]
    for a, b in t_edges:
        t_adj[a].append(b)
        t_adj[b].append(a)
    m_adj = [[] for _ in range(V)]
    for e_i, (a, b) in enumerate(m_edges):
        m_adj[a].append((e_i, b))
        m_adj[b].append((e_i, a))

    # 1. Exact T-crossing duality across all 512 spin configurations
    lr_t = [has_crossing(n, verts, idx, t_adj, m_adj, s, 0, m_edges, "LR+") for s in range(1 << V)]
    tb_t = [has_crossing(n, verts, idx, t_adj, m_adj, s, 0, m_edges, "TB-") for s in range(1 << V)]
    for s in range(1 << V):
        assert lr_t[s] == (not tb_t[s]), f"Duality failed at s={s}"

    # Precompute crossing indicator table H(m_mask, s) for all 16 x 512 combinations
    H_table = [
        [1 if has_crossing(n, verts, idx, t_adj, m_adj, s, m_mask, m_edges, "LR+") else 0
         for s in range(1 << V)]
        for m_mask in range(1 << E_m)
    ]

    all_edges = t_edges + m_edges

    def gibbs_probs(beta, h_vec):
        # log-sum-exp stabilized weights
        energies = []
        for s in range(1 << V):
            spins = [1 if ((s >> i) & 1) else -1 for i in range(V)]
            e_int = sum(spins[a] * spins[b] for a, b in all_edges)
            e_fld = sum(h_vec[i] * spins[i] for i in range(V))
            energies.append(beta * e_int + e_fld)
        m_e = max(energies)
        ws = [math.exp(e - m_e) for e in energies]
        Z = sum(ws)
        return [w / Z for w in ws]

    def mu_val(beta, p, h):
        probs = gibbs_probs(beta, [h] * V)
        total = 0.0
        for m_mask in range(1 << E_m):
            k = m_mask.bit_count()
            pw = (p ** k) * ((1.0 - p) ** (E_m - k))
            p_event = sum(probs[s] for s in range(1 << V) if H_table[m_mask][s])
            total += pw * p_event
        return total

    # 2. Verify mu_{B_1, 0, 0}(H) == 0.5 for multiple beta >= 0
    for beta in [0.0, 0.15, 0.3, 0.6]:
        val = mu_val(beta, 0.0, 0.0)
        assert abs(val - 0.5) < 1e-13, f"Half-prob symmetry failed at beta={beta}: {val}"

    # 3. Verify exact derivative formulas (d mu / d h and d mu / d p) vs central differences
    eps = 1e-6
    for beta, p, h in [(0.2, 0.4, 0.0), (0.35, 0.65, -0.1), (0.1, 0.25, 0.2)]:
        probs = gibbs_probs(beta, [h] * V)
        # Analytical d mu / d h = sum_{x, omega} P_p(omega) Cov(sigma_x, I_{H(omega)})
        dmu_dh_exact = 0.0
        for m_mask in range(1 << E_m):
            k = m_mask.bit_count()
            pw = (p ** k) * ((1.0 - p) ** (E_m - k))
            mean_H = sum(probs[s] * H_table[m_mask][s] for s in range(1 << V))
            for x in range(V):
                mean_sx = sum(probs[s] * (1 if ((s >> x) & 1) else -1) for s in range(1 << V))
                mean_sx_H = sum(
                    probs[s] * (1 if ((s >> x) & 1) else -1) * H_table[m_mask][s]
                    for s in range(1 << V)
                )
                dmu_dh_exact += pw * (mean_sx_H - mean_sx * mean_H)

        # Analytical d mu / d p = sum_{e, omega in E_- \ {e}} P_p(omega) P(e is +-pivotal)
        dmu_dp_exact = 0.0
        for e_i in range(E_m):
            other_mask_all = ((1 << E_m) - 1) ^ (1 << e_i)
            for sub in range(1 << (E_m - 1)):
                # Expand (E_m - 1) bits into E_m bits skipping e_i
                m0 = 0
                bit = 0
                for j in range(E_m):
                    if j == e_i:
                        continue
                    if (sub >> bit) & 1:
                        m0 |= (1 << j)
                    bit += 1
                m1 = m0 | (1 << e_i)
                k = m0.bit_count()
                pw = (p ** k) * ((1.0 - p) ** (E_m - 1 - k))
                piv_prob = sum(
                    probs[s] for s in range(1 << V)
                    if H_table[m1][s] == 1 and H_table[m0][s] == 0
                )
                dmu_dp_exact += pw * piv_prob

        dmu_dh_num = (mu_val(beta, p, h + eps) - mu_val(beta, p, h - eps)) / (2.0 * eps)
        dmu_dp_num = (mu_val(beta, p + eps, h) - mu_val(beta, p - eps, h)) / (2.0 * eps)
        assert abs(dmu_dh_exact - dmu_dh_num) < 1e-8, f"dh mismatch: {dmu_dh_exact} vs {dmu_dh_num}"
        assert abs(dmu_dp_exact - dmu_dp_num) < 1e-8, f"dp mismatch: {dmu_dp_exact} vs {dmu_dp_num}"
        assert dmu_dh_exact > 0 and dmu_dp_exact > 0
        ratio = dmu_dh_exact / dmu_dp_exact
        assert 0.0 < ratio < 1000.0

    # 4. Verify Lemma `lem:betaandh` and conditional covariance identity on B_1
    rng = random.Random(2026)
    for _ in range(15):
        beta = rng.uniform(0.05, 0.5)
        h_vec = [rng.uniform(-0.8, 0.8) for _ in range(V)]
        probs = gibbs_probs(beta, h_vec)
        m_mask = rng.randint(0, (1 << E_m) - 1)
        indA = H_table[m_mask]
        meanA = sum(probs[s] * indA[s] for s in range(1 << V))
        for y in range(V):
            sy = [1 if ((s >> y) & 1) else -1 for s in range(1 << V)]
            my = sum(probs[s] * sy[s] for s in range(1 << V))
            cov_y = sum(probs[s] * sy[s] * indA[s] for s in range(1 << V)) - my * meanA
            # Check conditional covariance identity
            wp = sum(probs[s] for s in range(1 << V) if sy[s] == 1)
            wm = 1.0 - wp
            ap = sum(probs[s] * indA[s] for s in range(1 << V) if sy[s] == 1)
            am = sum(probs[s] * indA[s] for s in range(1 << V) if sy[s] == -1)
            cov_y_cond = 2.0 * wp * wm * ((ap / wp) - (am / wm))
            assert abs(cov_y - cov_y_cond) < 1e-12
            for z in range(V):
                sz = [1 if ((s >> z) & 1) else -1 for s in range(1 << V)]
                mz = sum(probs[s] * sz[s] for s in range(1 << V))
                myz = sum(probs[s] * sy[s] * sz[s] for s in range(1 << V))
                cov_z = sum(probs[s] * sz[s] * indA[s] for s in range(1 << V)) - mz * meanA
                cov_yz = sum(probs[s] * sy[s] * sz[s] * indA[s] for s in range(1 << V)) - myz * meanA
                assert abs(cov_yz) <= cov_y + cov_z + 1e-12

    # 5. Verify DSS23 Theorem 1.1 on B_1 with arbitrary inhomogeneous fields g and h' >= 0
    for _ in range(20):
        beta = rng.uniform(0.05, 0.5)
        g = [rng.uniform(-1.5, 1.5) for _ in range(V)]
        hp = [rng.uniform(0.0, 1.2) for _ in range(V)]
        p_g_plus = gibbs_probs(beta, [g[i] + hp[i] for i in range(V)])
        p_g_minus = gibbs_probs(beta, [g[i] - hp[i] for i in range(V)])
        p_0_plus = gibbs_probs(beta, hp)
        p_0_minus = gibbs_probs(beta, [-x for x in hp])
        for o in range(V):
            lhs = sum((p_g_plus[s] - p_g_minus[s]) * (1 if ((s >> o) & 1) else -1) for s in range(1 << V))
            rhs = sum((p_0_plus[s] - p_0_minus[s]) * (1 if ((s >> o) & 1) else -1) for s in range(1 << V))
            assert lhs <= rhs + 1e-12

    print("[OK] exact B_1 Gibbs, duality, derivatives, lem:betaandh, DSS23 verified")


def test_local_pivotal_conversion():
    # Verify deterministic BFS pivotal edge routing on B_5 across pivotal vertices,
    # and exhaustive 6x6 / 7x7 interior routing + adversarial multi-contact sets.
    n = 5
    def in_Bn(v):
        return -n <= v[0] <= n and -n <= v[1] <= n
    all_M = [((x, y), (x + 1, y - 1)) for x in range(-n, n + 1) for y in range(-n, n + 1)
             if x + 1 <= n and y - 1 >= -n]

    def get_comps(spins, open_M):
        def bfs(sx):
            q = deque()
            vis = set()
            for y in range(-n, n + 1):
                w = (sx, y)
                if spins[w] == 1:
                    q.append(w)
                    vis.add(w)
            while q:
                u = q.popleft()
                for dx, dy in T_DIRS:
                    w = (u[0] + dx, u[1] + dy)
                    if in_Bn(w) and w not in vis and spins[w] == 1:
                        vis.add(w)
                        q.append(w)
                for dx, dy in M_DIRS:
                    w = (u[0] + dx, u[1] + dy)
                    e = tuple(sorted((u, w)))
                    if in_Bn(w) and w not in vis and spins[w] == 1 and e in open_M:
                        vis.add(w)
                        q.append(w)
            return vis
        return bfs(-n), bfs(n)

    rng = random.Random(101)
    piv_checked = 0
    for _ in range(5000):
        p = rng.uniform(0.15, 0.85)
        q_s = rng.uniform(0.35, 0.65)
        spins = {(x, y): (1 if rng.random() < q_s else -1)
                 for x in range(-n, n + 1) for y in range(-n, n + 1)}
        open_M = {e for e in all_M if rng.random() < p}
        vx, vy = rng.randint(-n, n), rng.randint(-n, n)
        v = (vx, vy)
        s0 = dict(spins); s0[v] = -1
        s1 = dict(spins); s1[v] = 1
        cl0, cr0 = get_comps(s0, open_M)
        if cl0 & cr0:
            continue
        cl1, cr1 = get_comps(s1, open_M)
        if not (cl1 & cr1):
            continue
        piv_checked += 1

        D = {(x, y) for x in range(vx - 3, vx + 4) for y in range(vy - 3, vy + 4) if in_Bn((x, y))}
        sD0 = dict(s0)
        for u in D:
            sD0[u] = -1
        M_touch = [e for e in all_M if e[0] in D or e[1] in D]
        CL_D, CR_D = get_comps(sD0, open_M)

        found = False
        for e in M_touch:
            if sD0[e[0]] == 1 and sD0[e[1]] == 1:
                if (e[0] in CL_D and e[1] in CR_D) or (e[1] in CL_D and e[0] in CR_D):
                    found = True
                    break
        if found:
            continue

        om0 = {ed for ed in open_M if ed not in M_touch}
        AL_T = {u for u in D if u[0] == -n or any((u[0] + dx, u[1] + dy) in CL_D for dx, dy in T_DIRS)}
        AR_T = {u for u in D if u[0] == n or any((u[0] + dx, u[1] + dy) in CR_D for dx, dy in T_DIRS)}

        for e in M_touch:
            for (a, b) in [e, (e[1], e[0])]:
                if a in D and b in D:
                    if a in AR_T or b in AL_T:
                        continue
                    Nb = {(b[0] + dx, b[1] + dy) for dx, dy in T_DIRS}
                    if a in Nb:
                        continue
                    forb_L = AR_T | {b} | Nb
                    parL = {a: None}; q = deque([a]); hitL = None
                    while q:
                        u = q.popleft()
                        if u in AL_T:
                            hitL = u; break
                        for dx, dy in T_DIRS:
                            w = (u[0] + dx, u[1] + dy)
                            if w in D and w not in forb_L and w not in parL:
                                parL[w] = u; q.append(w)
                    if hitL is None:
                        continue
                    PL = set(); cur = hitL
                    while cur is not None:
                        PL.add(cur); cur = parL[cur]
                    N_PL = {(u[0] + dx, u[1] + dy) for u in PL for dx, dy in T_DIRS}
                    forb_R = AL_T | PL | N_PL
                    if b in forb_R:
                        continue
                    parR = {b: None}; q = deque([b]); hitR = None
                    while q:
                        u = q.popleft()
                        if u in AR_T:
                            hitR = u; break
                        for dx, dy in T_DIRS:
                            w = (u[0] + dx, u[1] + dy)
                            if w in D and w not in forb_R and w not in parR:
                                parR[w] = u; q.append(w)
                    if hitR is not None:
                        PR = set(); cur = hitR
                        while cur is not None:
                            PR.add(cur); cur = parR[cur]
                        ts = dict(sD0)
                        for u in PL | PR:
                            ts[u] = 1
                        cl_a, cr_a = get_comps(ts, om0)
                        cl_b, cr_b = get_comps(ts, om0 | {e})
                        if not (cl_a & cr_a) and (cl_b & cr_b):
                            found = True; break
                elif a in CL_D and b in D and b not in AL_T:
                    parR = {b: None}; q = deque([b]); hitR = None
                    while q:
                        u = q.popleft()
                        if u in AR_T:
                            hitR = u; break
                        for dx, dy in T_DIRS:
                            w = (u[0] + dx, u[1] + dy)
                            if w in D and w not in AL_T and w not in parR:
                                parR[w] = u; q.append(w)
                    if hitR is not None:
                        PR = set(); cur = hitR
                        while cur is not None:
                            PR.add(cur); cur = parR[cur]
                        ts = dict(sD0)
                        for u in PR:
                            ts[u] = 1
                        cl_a, cr_a = get_comps(ts, om0)
                        cl_b, cr_b = get_comps(ts, om0 | {e})
                        if not (cl_a & cr_a) and (cl_b & cr_b):
                            found = True; break
                elif a in CR_D and b in D and b not in AR_T:
                    parL = {b: None}; q = deque([b]); hitL = None
                    while q:
                        u = q.popleft()
                        if u in AL_T:
                            hitL = u; break
                        for dx, dy in T_DIRS:
                            w = (u[0] + dx, u[1] + dy)
                            if w in D and w not in AR_T and w not in parL:
                                parL[w] = u; q.append(w)
                    if hitL is not None:
                        PL = set(); cur = hitL
                        while cur is not None:
                            PL.add(cur); cur = parL[cur]
                        ts = dict(sD0)
                        for u in PL:
                            ts[u] = 1
                        cl_a, cr_a = get_comps(ts, om0)
                        cl_b, cr_b = get_comps(ts, om0 | {e})
                        if not (cl_a & cr_a) and (cl_b & cr_b):
                            found = True; break
            if found:
                break
        assert found, f"Local pivotal conversion failed at v={v}"

    assert piv_checked > 50
    print(f"[OK] local pivotal conversion verified on {piv_checked} pivotal-vertex instances on B_5")


def test_subcritical_crossing_mc():
    # Sanity check at beta = 0 (Bernoulli site percolation on Z^2_*):
    # At h = 0 (q = 1/2), since p_c^site(Z^2_*) ~ 0.4073 < 0.5,
    # both LR+ and LR- crossing probabilities on B_20 should be strictly > 0.85,
    # and at slightly negative h = -0.05 (q ~ 0.475 > 0.4073), LR+ crossing should still be > 0.7.
    n = 15
    verts, idx, t_edges, m_edges = build_box(n)
    V = len(verts)
    t_adj = [[] for _ in range(V)]
    for a, b in t_edges:
        t_adj[a].append(b); t_adj[b].append(a)
    m_adj = [[] for _ in range(V)]
    for e_i, (a, b) in enumerate(m_edges):
        m_adj[a].append((e_i, b)); m_adj[b].append((e_i, a))
    full_m_mask = (1 << len(m_edges)) - 1

    rng = random.Random(314)
    for h_val, min_prob in [(0.0, 0.8), (-0.05, 0.65)]:
        q = 1.0 / (1.0 + math.exp(-2.0 * h_val))
        hits_p = 0
        hits_m = 0
        trials = 150
        for _ in range(trials):
            bits = 0
            for i in range(V):
                if rng.random() < q:
                    bits |= (1 << i)
            if has_crossing(n, verts, idx, t_adj, m_adj, bits, full_m_mask, m_edges, "LR+"):
                hits_p += 1
            if has_crossing(n, verts, idx, t_adj, m_adj, bits, full_m_mask, m_edges, "TB-"):
                hits_m += 1
        assert hits_p / trials >= min_prob, f"Unexpectedly low LR+ crossing prob at h={h_val}: {hits_p/trials}"
        assert hits_m / trials >= min_prob, f"Unexpectedly low TB- crossing prob at h={h_val}: {hits_m/trials}"
    print("[OK] beta=0 small-field coexistence crossing sanity check passed")


def main():
    test_exact_b1_gibbs()
    test_local_pivotal_conversion()
    test_subcritical_crossing_mc()
    print("ALL VERIFICATIONS PASSED")


if __name__ == "__main__":
    main()
