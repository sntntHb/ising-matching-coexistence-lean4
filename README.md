# Coexistence of Infinite $`+`$ and $`-`$ Clusters in the Ising Model on $`\mathbb{Z}_*^2`$ (`ORB-PHYS-48`)

[![Verify Lean 4](https://github.com/sntntHb/ising-matching-coexistence-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/ising-matching-coexistence-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24723676.svg)](https://doi.org/10.5281/zenodo.24723676)
[![Concept DOI](https://img.shields.io/badge/Concept%20DOI-10.5281%2Fzenodo.24723675-blue)](https://doi.org/10.5281/zenodo.24723675)
[![Unsolved Science PR](https://img.shields.io/badge/Unsolved%20Science-PR%20%233468%20(CI%203%2F3%20PASS)-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/3468)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-48** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): proving affirmatively the conjecture in Remark 4 of Jiang and Lang ([`arXiv:2503.21147`](https://arxiv.org/abs/2503.21147)) for every subcritical inverse temperature $`\beta \in [0, \beta_c(\mathbb{Z}_*^2))`$: there exists $`h_c(\beta) > 0`$ such that whenever $`|h| < h_c(\beta)`$, the unique infinite-volume Gibbs measure $`P_{\beta, h}`$ contains $`P_{\beta, h}`$-almost surely a unique infinite $`+`$ cluster and a unique infinite $`-`$ cluster.

- **Version DOI (v1.0.0):** [`10.5281/zenodo.24723676`](https://doi.org/10.5281/zenodo.24723676)
- **Concept DOI (All versions):** [`10.5281/zenodo.24723675`](https://doi.org/10.5281/zenodo.24723675)
- **Unsolved Science PR:** [Okidoki9903/unsolved-science#3468](https://github.com/Okidoki9903/unsolved-science/pull/3468) (CI 3/3 PASS)

---

## Proof Overview & Formalized Theorems

Using the disjoint decomposition $`\mathbb{Z}_*^2 = \mathbb{T} \sqcup E_-`$ with Bernoulli($`p`$) selection on slope-$`-1`$ diagonals $`E_-`$, the proof establishes:
1. **Stochastic Comparison without Ratio Mixing:** Derived directly from Ding–Song–Sun ([`arXiv:2107.09243`](https://arxiv.org/abs/2107.09243), Theorem 1.1) + GKS + subcritical exponential decay (`[ABF87, DCRT19]`).
2. **Covariance Stability & Uniform Differential Inequality:** FKG (`lem:betaandh`) + Grönwall stability + deterministic local pivotal conversion across all topological subcases (including $`k=1`$ and $`k=0`$ acute-corner gadgets) yield $`\partial_h \mu_{\Lambda, p, h}(\mathcal{H}) \le \gamma(p, h)\,\partial_p \mu_{\Lambda, p, h}(\mathcal{H})`$.
3. **Self-Matching Half-Probability & Sharpness:** Triangulation duality + reflection/spin-flip symmetry at $`(p,h)=(0,0)`$, DCRT/OSSS sharpness in $`h`$, and Burton–Keane uniqueness.

In [`IsingMatchingCoexistence.lean`](IsingMatchingCoexistence.lean) (591 lines, **153 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Lean Symbol | Mathematical Role |
|---|---|
| `starAdj_iff_tri_or_anti`, `starAdj_box_separation` | Disjoint edge decomposition $`E_* = E_{\mathbb{T}} \sqcup E_-`$ and vertex-boundary cut property |
| `reflectDiag_preserves_*`, `negV2_preserves_*` | Exact lattice-automorphism and boundary-side symmetries |
| `cov_prod_le_sum`, `cov_cond_identity` | Unnormalized FKG bound `lem:betaandh` and conditional covariance identity |
| `pivotal_partition`, `diff_absorption_bound` | Pivotal decomposition and differential absorption algebra |
| `crossing_prob_half`, `B1_all512_duality`, `B1_tri_crossing_duality` | Symmetry half-probability theorem and exhaustive 512-config $`\mathbb{T}`$-duality on $`B_1`$ |
| `detour4_*`, `corner_bridge_pivotality` | $`4\times 4`$ $`\mathbb{T}`$-detour and acute-corner bridge pivotality gadgets |

---

## Repository Contents

- [`IsingMatchingCoexistence.lean`](IsingMatchingCoexistence.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`exit 0`, exact $`B_1`$ Gibbs/duality/derivatives/`lem:betaandh`/DSS23, 116 pivotal-vertex conversion instances on $`B_5`$, and $`\beta=0`$ small-field coexistence check).
- [`paper/ising_matching_coexistence.tex`](paper/ising_matching_coexistence.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean IsingMatchingCoexistence.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
