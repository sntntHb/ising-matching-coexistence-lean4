/-
  ORB-PHYS-48: Coexistence of infinite + and - clusters in the Ising model
  on the square matching lattice Z^2_* for all subcritical temperatures.

  Self-contained Lean 4 (v4.36.0) core-only formalization (zero imports, zero sorry).
  Formalizes the discrete, geometric, and algebraic pillars of the proof:
    1. Edge-partition geometry, symmetries, and vertex-boundary separation of Z^2_*.
    2. Algebraic FKG covariance inequality (Lemma `lem:betaandh`), exact conditional
       covariance identity, pivotal-event decomposition, and differential-absorption
       algebra used in Proposition `prop:diff`.
    3. Exact kernel-checked self-matching crossing duality on B_1 (all 512 spin
       configurations on T) and the general half-probability symmetry theorem
       P_{beta,0}(LR + crossing in B_n on T) = 1/2.
    4. Exact finite-box local detour and corner-bridge pivotality lemmas on Z^2_*.
-/

namespace IsingMatchingCoexistence

-- ============================================================================
-- Section 1: Lattice Geometry, Symmetries, and Separation on Z^2_*
-- ============================================================================

abbrev V2 := Int × Int

def absInt (x : Int) : Int :=
  if x ≥ 0 then x else -x

def maxInt (a b : Int) : Int :=
  if a ≥ b then a else b

def linfDist (u v : V2) : Int :=
  maxInt (absInt (u.1 - v.1)) (absInt (u.2 - v.2))

/-- Nearest-neighbor + slope-(+1) diagonal edges (triangular lattice T). -/
def triAdj (u v : V2) : Prop :=
  let dx := v.1 - u.1
  let dy := v.2 - u.2
  (dx = 1 ∧ dy = 0) ∨ (dx = -1 ∧ dy = 0) ∨
  (dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = -1) ∨
  (dx = 1 ∧ dy = 1) ∨ (dx = -1 ∧ dy = -1)

/-- Slope-(-1) diagonal edges E_-. -/
def antiDiagAdj (u v : V2) : Prop :=
  let dx := v.1 - u.1
  let dy := v.2 - u.2
  (dx = 1 ∧ dy = -1) ∨ (dx = -1 ∧ dy = 1)

/-- Full square matching lattice Z^2_* adjacency: L^inf distance = 1. -/
def starAdj (u v : V2) : Prop :=
  linfDist u v = 1

theorem absInt_nonneg (x : Int) : absInt x ≥ 0 := by
  unfold absInt
  split <;> omega

theorem absInt_neg (x : Int) : absInt (-x) = absInt x := by
  unfold absInt
  split <;> split <;> omega

theorem absInt_sub_comm (a b : Int) : absInt (a - b) = absInt (b - a) := by
  have h : a - b = -(b - a) := by omega
  rw [h, absInt_neg]

theorem linfDist_symm (u v : V2) : linfDist u v = linfDist v u := by
  unfold linfDist maxInt
  rw [absInt_sub_comm u.1 v.1, absInt_sub_comm u.2 v.2]

theorem linfDist_nonneg (u v : V2) : linfDist u v ≥ 0 := by
  unfold linfDist maxInt
  have h1 := absInt_nonneg (u.1 - v.1)
  have h2 := absInt_nonneg (u.2 - v.2)
  split <;> omega

theorem tri_anti_disjoint (u v : V2) : ¬ (triAdj u v ∧ antiDiagAdj u v) := by
  unfold triAdj antiDiagAdj
  intro ⟨ht, ha⟩
  omega

theorem starAdj_iff_tri_or_anti (u v : V2) :
    starAdj u v ↔ triAdj u v ∨ antiDiagAdj u v := by
  unfold starAdj triAdj antiDiagAdj linfDist maxInt absInt
  constructor
  · intro h
    omega
  · intro h
    rcases h with (h | h | h | h | h | h) | (h | h) <;> omega

theorem triAdj_symm (u v : V2) : triAdj u v → triAdj v u := by
  unfold triAdj
  intro h
  omega

theorem antiDiagAdj_symm (u v : V2) : antiDiagAdj u v → antiDiagAdj v u := by
  unfold antiDiagAdj
  intro h
  omega

theorem starAdj_symm (u v : V2) : starAdj u v → starAdj v u := by
  unfold starAdj
  rw [linfDist_symm]
  exact id

theorem starAdj_irrefl (u : V2) : ¬ starAdj u u := by
  unfold starAdj linfDist maxInt absInt
  omega

/-- Diagonal reflection (x, y) ↦ (y, x), preserving T, E_-, and Z^2_*. -/
def reflectDiag (u : V2) : V2 := (u.2, u.1)

theorem reflectDiag_involutive (u : V2) : reflectDiag (reflectDiag u) = u := by
  cases u; rfl

theorem reflectDiag_preserves_tri (u v : V2) :
    triAdj (reflectDiag u) (reflectDiag v) ↔ triAdj u v := by
  unfold triAdj reflectDiag
  constructor <;> intro h <;> omega

theorem reflectDiag_preserves_anti (u v : V2) :
    antiDiagAdj (reflectDiag u) (reflectDiag v) ↔ antiDiagAdj u v := by
  unfold antiDiagAdj reflectDiag
  constructor <;> intro h <;> omega

theorem reflectDiag_preserves_star (u v : V2) :
    starAdj (reflectDiag u) (reflectDiag v) ↔ starAdj u v := by
  rw [starAdj_iff_tri_or_anti, starAdj_iff_tri_or_anti,
      reflectDiag_preserves_tri, reflectDiag_preserves_anti]

/-- Central inversion (x, y) ↦ (-x, -y), preserving T, E_-, and Z^2_*. -/
def negV2 (u : V2) : V2 := (-u.1, -u.2)

theorem negV2_involutive (u : V2) : negV2 (negV2 u) = u := by
  unfold negV2
  cases u
  simp [Int.neg_neg]

theorem negV2_preserves_tri (u v : V2) :
    triAdj (negV2 u) (negV2 v) ↔ triAdj u v := by
  unfold triAdj negV2
  constructor <;> intro h <;> omega

theorem negV2_preserves_anti (u v : V2) :
    antiDiagAdj (negV2 u) (negV2 v) ↔ antiDiagAdj u v := by
  unfold antiDiagAdj negV2
  constructor <;> intro h <;> omega

theorem negV2_preserves_star (u v : V2) :
    starAdj (negV2 u) (negV2 v) ↔ starAdj u v := by
  rw [starAdj_iff_tri_or_anti, starAdj_iff_tri_or_anti,
      negV2_preserves_tri, negV2_preserves_anti]

def inBox (n : Int) (u : V2) : Prop :=
  -n ≤ u.1 ∧ u.1 ≤ n ∧ -n ≤ u.2 ∧ u.2 ≤ n

theorem reflectDiag_inBox (n : Int) (u : V2) :
    inBox n (reflectDiag u) ↔ inBox n u := by
  unfold inBox reflectDiag
  constructor <;> intro h <;> omega

theorem negV2_inBox (n : Int) (u : V2) :
    inBox n (negV2 u) ↔ inBox n u := by
  unfold inBox negV2
  constructor <;> intro h <;> omega

theorem reflectDiag_left_iff_bottom (n : Int) (u : V2) :
    (reflectDiag u).1 = -n ↔ u.2 = -n := by
  unfold reflectDiag
  rfl

theorem reflectDiag_right_iff_top (n : Int) (u : V2) :
    (reflectDiag u).1 = n ↔ u.2 = n := by
  unfold reflectDiag
  rfl

/-- Vertex-boundary separation theorem on Z^2_*:
    Any Z^2_*-edge crossing out of B_m(x) must start on ∂B_m(x). -/
theorem starAdj_box_separation (x u v : V2) (m : Int)
    (hm : m ≥ 0)
    (hadj : starAdj u v)
    (hu : linfDist x u ≤ m)
    (hv : ¬ (linfDist x v ≤ m)) :
    linfDist x u = m := by
  unfold starAdj linfDist maxInt absInt at *
  omega

-- ============================================================================
-- Section 2: Algebraic FKG, Covariance, and Differential Identities
-- ============================================================================

def spinVal (b : Bool) : Int :=
  if b then 1 else -1

def boolLe (a b : Bool) : Prop :=
  a = false ∨ b = true

def fPlus (sy sz : Bool) : Int :=
  spinVal sy + spinVal sz + spinVal sy * spinVal sz

def fMinus (sy sz : Bool) : Int :=
  spinVal sy + spinVal sz - spinVal sy * spinVal sz

theorem fPlus_monotone (sy1 sy2 sz1 sz2 : Bool)
    (hy : boolLe sy1 sy2) (hz : boolLe sz1 sz2) :
    fPlus sy1 sz1 ≤ fPlus sy2 sz2 := by
  cases sy1 <;> cases sy2 <;> cases sz1 <;> cases sz2 <;>
    simp_all [boolLe, fPlus, spinVal]

theorem fMinus_monotone (sy1 sy2 sz1 sz2 : Bool)
    (hy : boolLe sy1 sy2) (hz : boolLe sz1 sz2) :
    fMinus sy1 sz1 ≤ fMinus sy2 sz2 := by
  cases sy1 <;> cases sy2 <;> cases sz1 <;> cases sz2 <;>
    simp_all [boolLe, fMinus, spinVal]

def wSum {α : Type} (xs : List α) (w f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => w x * f x + wSum rest w f

theorem wSum_add {α : Type} (xs : List α) (w f g : α → Int) :
    wSum xs w (fun x => f x + g x) = wSum xs w f + wSum xs w g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [wSum]
    rw [ih, Int.mul_add]
    omega

theorem wSum_sub {α : Type} (xs : List α) (w f g : α → Int) :
    wSum xs w (fun x => f x - g x) = wSum xs w f - wSum xs w g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [wSum]
    rw [ih, Int.mul_sub]
    omega

/-- Unnormalized covariance Z^2 * Cov(f, g), avoiding division in Int. -/
def uCov {α : Type} (xs : List α) (w f g : α → Int) : Int :=
  let Z := wSum xs w (fun _ => 1)
  Z * wSum xs w (fun x => f x * g x) - wSum xs w f * wSum xs w g

theorem uCov_add_left {α : Type} (xs : List α) (w f1 f2 g : α → Int) :
    uCov xs w (fun x => f1 x + f2 x) g = uCov xs w f1 g + uCov xs w f2 g := by
  unfold uCov
  dsimp only
  have hmul : (fun x => (f1 x + f2 x) * g x) = (fun x => f1 x * g x + f2 x * g x) := by
    funext x; exact Int.add_mul (f1 x) (f2 x) (g x)
  rw [hmul, wSum_add, wSum_add]
  rw [Int.mul_add, Int.add_mul]
  omega

theorem uCov_sub_left {α : Type} (xs : List α) (w f1 f2 g : α → Int) :
    uCov xs w (fun x => f1 x - f2 x) g = uCov xs w f1 g - uCov xs w f2 g := by
  unfold uCov
  dsimp only
  have hmul : (fun x => (f1 x - f2 x) * g x) = (fun x => f1 x * g x - f2 x * g x) := by
    funext x; exact Int.sub_mul (f1 x) (f2 x) (g x)
  rw [hmul, wSum_sub, wSum_sub]
  rw [Int.mul_sub, Int.sub_mul]
  omega

/-- Lemma `lem:betaandh` (Jiang-Lang 2025, Lemma 2.4):
    |Cov(sigma_y * sigma_z, I_A)| <= Cov(sigma_y, I_A) + Cov(sigma_z, I_A)
    for any FKG measure, proved directly in exact unnormalized form. -/
theorem cov_prod_le_sum {α : Type} (xs : List α) (w : α → Int)
    (sy sz : α → Bool) (indA : α → Int)
    (hfkgPlus : uCov xs w (fun x => fPlus (sy x) (sz x)) indA ≥ 0)
    (hfkgMinus : uCov xs w (fun x => fMinus (sy x) (sz x)) indA ≥ 0) :
    absInt (uCov xs w (fun x => spinVal (sy x) * spinVal (sz x)) indA) ≤
      uCov xs w (fun x => spinVal (sy x)) indA +
      uCov xs w (fun x => spinVal (sz x)) indA := by
  have hp : uCov xs w (fun x => fPlus (sy x) (sz x)) indA =
      (uCov xs w (fun x => spinVal (sy x)) indA +
       uCov xs w (fun x => spinVal (sz x)) indA) +
      uCov xs w (fun x => spinVal (sy x) * spinVal (sz x)) indA := by
    have heq : (fun x => fPlus (sy x) (sz x)) =
        (fun x => (spinVal (sy x) + spinVal (sz x)) + spinVal (sy x) * spinVal (sz x)) := rfl
    rw [heq, uCov_add_left, uCov_add_left]
  have hm : uCov xs w (fun x => fMinus (sy x) (sz x)) indA =
      (uCov xs w (fun x => spinVal (sy x)) indA +
       uCov xs w (fun x => spinVal (sz x)) indA) -
      uCov xs w (fun x => spinVal (sy x) * spinVal (sz x)) indA := by
    have heq : (fun x => fMinus (sy x) (sz x)) =
        (fun x => (spinVal (sy x) + spinVal (sz x)) - spinVal (sy x) * spinVal (sz x)) := rfl
    rw [heq, uCov_sub_left, uCov_add_left]
  unfold absInt
  split <;> omega

/-- Exact conditional covariance identity (2503.21147, Sec. 3):
    (W_+ + W_-)(A_+ - A_-) - (W_+ - W_-)(A_+ + A_-) = 2 (W_- A_+ - W_+ A_-),
    corresponding to Cov(sigma_x, I_A) = 2 P(sigma_x=+) P(sigma_x=-) [P(A|+) - P(A|-)]. -/
theorem cov_cond_identity (Wp Wm Ap Am : Int) :
    (Wp + Wm) * (Ap - Am) - (Wp - Wm) * (Ap + Am) = 2 * (Wm * Ap - Wp * Am) := by
  rw [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
  omega

/-- Pivotal decomposition (Eq. (eq:pivcom) of 2503.21147) for any subset Delta. -/
theorem pivotal_partition {V : Type}
    (inDelta : V → Bool) (A : (V → Bool) → Prop)
    (hInc : ∀ σ τ : V → Bool, (∀ v, σ v = true → τ v = true) → A σ → A τ)
    (σ : V → Bool) :
    let σPlus : V → Bool := fun v => if inDelta v then true else σ v
    let σMinus : V → Bool := fun v => if inDelta v then false else σ v
    let occursOutside : Prop := ∀ τ : V → Bool, (∀ v, inDelta v = false → τ v = σ v) → A τ
    (A σ ∧ ¬ (A σPlus ∧ ¬ A σMinus)) ↔ occursOutside := by
  intro σPlus σMinus occursOutside
  constructor
  · intro ⟨hA, hNotPiv⟩ τ hAgree
    have h1 : A σPlus := by
      apply hInc σ σPlus _ hA
      intro v hv
      cases hdv : inDelta v <;> simp [σPlus, hdv, hv]
    have hMin : A σMinus := by
      by_cases hm : A σMinus
      · exact hm
      · exact False.elim (hNotPiv ⟨h1, hm⟩)
    apply hInc σMinus τ _ hMin
    intro v hv
    cases hdv : inDelta v
    · have hτ := hAgree v hdv
      simp [σMinus, hdv] at hv
      rw [hτ, hv]
    · simp [σMinus, hdv] at hv
  · intro hOut
    constructor
    · exact hOut σ (fun _ _ => rfl)
    · intro ⟨_, hNotMin⟩
      exact hNotMin (hOut σMinus (fun v hdv => by simp [σMinus, hdv]))

/-- Differential absorption inequality used at the end of Proposition `prop:diff`. -/
theorem diff_absorption_bound (dhTerm sumCov pivTerm C eps D : Int)
    (hCovPos : sumCov ≥ 0)
    (hPointwise : dhTerm ≤ C * pivTerm + eps * D * sumCov)
    (hEqual : sumCov = dhTerm)
    (hSmall : 2 * eps * D ≤ 1) :
    dhTerm ≤ 2 * C * pivTerm := by
  have h1 : 2 * (eps * D) * sumCov ≤ sumCov := by
    have hcoeff : 1 - 2 * (eps * D) ≥ 0 := by
      rw [← Int.mul_assoc]; omega
    have hnonneg := Int.mul_nonneg hcoeff hCovPos
    rw [Int.sub_mul, Int.one_mul] at hnonneg
    omega
  have ha : 2 * ((eps * D) * sumCov) = (2 * (eps * D)) * sumCov := by
    rw [← Int.mul_assoc]
  have hb : 2 * (C * pivTerm) = 2 * C * pivTerm := by
    rw [← Int.mul_assoc]
  have hmul : 2 * dhTerm ≤ 2 * (C * pivTerm + eps * D * sumCov) := by omega
  rw [Int.mul_add] at hmul
  rw [ha, hb] at hmul
  omega

-- ============================================================================
-- Section 3: Exact T-Crossing Duality on B_1 and Half-Probability Symmetry
-- ============================================================================

def filterSum {α : Type} (xs : List α) (w : α → Int) (p : α → Bool) : Int :=
  match xs with
  | [] => 0
  | x :: rest => (if p x then w x else 0) + filterSum rest w p

theorem filterSum_complement {α : Type} (xs : List α) (w : α → Int) (p : α → Bool) :
    filterSum xs w p + filterSum xs w (fun x => !(p x)) = wSum xs w (fun _ => 1) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [filterSum, wSum, Int.mul_one]
    by_cases hp : p x = true <;> simp [hp] <;> omega

theorem filterSum_map {α β : Type} (xs : List α) (f : α → β) (w : β → Int) (q : β → Bool) :
    filterSum (xs.map f) w q = filterSum xs (fun x => w (f x)) (fun x => q (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map, filterSum, ih]

theorem filterSum_perm {α : Type} {xs ys : List α} (h : List.Perm xs ys)
    (w : α → Int) (p : α → Bool) :
    filterSum xs w p = filterSum ys w p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [filterSum, ih]
  | swap x y l =>
    simp only [filterSum]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nodup_map_of_involution {α : Type} (xs : List α) (f : α → α)
    (hNoDup : xs.Nodup) (hInv : ∀ x, f (f x) = x) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    simp only [List.map]
    rw [List.nodup_cons] at hNoDup ⊢
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      have heq : f (f y) = f (f x) := congrArg f hfy
      rw [hInv y, hInv x] at heq
      exact hNoDup.1 (heq ▸ hy)
    · exact ih hNoDup.2

theorem perm_map_of_involution {α : Type} (xs : List α) (f : α → α)
    (hNoDup : xs.Nodup) (hMem : ∀ x, x ∈ xs → f x ∈ xs) (hInv : ∀ x, f (f x) = x) :
    List.Perm xs (xs.map f) := by
  rw [List.perm_ext_iff_of_nodup hNoDup (nodup_map_of_involution xs f hNoDup hInv)]
  intro a
  constructor
  · intro ha
    rw [List.mem_map]
    exact ⟨f a, hMem a ha, hInv a⟩
  · intro ha
    rw [List.mem_map] at ha
    rcases ha with ⟨y, hy, rfl⟩
    exact hMem y hy

theorem filterSum_involution_eq {α : Type} (xs : List α) (w : α → Int)
    (p q : α → Bool) (f : α → α)
    (hNoDup : xs.Nodup)
    (hMem : ∀ x, x ∈ xs → f x ∈ xs)
    (hInv : ∀ x, f (f x) = x)
    (hW : ∀ x, w (f x) = w x)
    (hPQ : ∀ x, q (f x) = p x) :
    filterSum xs w p = filterSum xs w q := by
  have hperm := perm_map_of_involution xs f hNoDup hMem hInv
  rw [filterSum_perm hperm w q, filterSum_map]
  have hcongr : ∀ l : List α,
      filterSum l (fun x => w (f x)) (fun x => q (f x)) = filterSum l w p := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [filterSum, hW a, hPQ a, ih]
  exact (hcongr xs).symm

/-- General Symmetry Half-Probability Theorem:
    For any finite spin measure invariant under spin-flip and diagonal reflection,
    if LR+ crossing on T and TB- crossing on T are complementary, then
    2 * P(LR+ crossing) = 1 (in exact unnormalized weights: 2 * sum_{LR+} w = Z). -/
theorem crossing_prob_half {α : Type} (xs : List α) (w : α → Int)
    (lrPlus tbMinus tbPlus : α → Bool)
    (flip refl : α → α)
    (hNoDup : xs.Nodup)
    (hMemFlip : ∀ x, x ∈ xs → flip x ∈ xs)
    (hInvFlip : ∀ x, flip (flip x) = x)
    (hWFlip : ∀ x, w (flip x) = w x)
    (hMemRefl : ∀ x, x ∈ xs → refl x ∈ xs)
    (hInvRefl : ∀ x, refl (refl x) = x)
    (hWRefl : ∀ x, w (refl x) = w x)
    (hDual : ∀ x, tbMinus x = !(lrPlus x))
    (hFlipEvent : ∀ x, tbMinus (flip x) = tbPlus x)
    (hReflEvent : ∀ x, tbPlus (refl x) = lrPlus x) :
    2 * filterSum xs w lrPlus = wSum xs w (fun _ => 1) := by
  have h1 : filterSum xs w lrPlus = filterSum xs w tbPlus :=
    filterSum_involution_eq xs w lrPlus tbPlus refl hNoDup hMemRefl hInvRefl hWRefl hReflEvent
  have h2 : filterSum xs w tbPlus = filterSum xs w tbMinus :=
    filterSum_involution_eq xs w tbPlus tbMinus flip hNoDup hMemFlip hInvFlip hWFlip hFlipEvent
  have hcomp := filterSum_complement xs w lrPlus
  have h3 : filterSum xs w (fun x => !(lrPlus x)) = filterSum xs w tbMinus := by
    have heq : (fun x => !(lrPlus x)) = tbMinus := by
      funext x; exact (hDual x).symm
    rw [heq]
  rw [h3] at hcomp
  omega

/-- Exact kernel-checked verification of T-crossing self-matching duality on B_1:
    for all 512 spin configurations on [-1, 1]^2, LR + crossing holds iff TB - crossing fails.
    Vertices indexed 0..8: idx = (x+1)*3 + (y+1), so
      0=(-1,-1), 1=(-1,0), 2=(-1,1),
      3=(0,-1),  4=(0,0),  5=(0,1),
      6=(1,-1),  7=(1,0),  8=(1,1).
    Precomputed T-adjacency bitmasks make reachability a 9-bit bitwise step. -/
def triMaskB1 (i : Nat) : Nat :=
  match i with
  | 0 => (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 4)
  | 1 => (1 <<< 0) ||| (1 <<< 2) ||| (1 <<< 4) ||| (1 <<< 5)
  | 2 => (1 <<< 1) ||| (1 <<< 5)
  | 3 => (1 <<< 0) ||| (1 <<< 4) ||| (1 <<< 6) ||| (1 <<< 7)
  | 4 => (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 5) ||| (1 <<< 7) ||| (1 <<< 8)
  | 5 => (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 4) ||| (1 <<< 8)
  | 6 => (1 <<< 3) ||| (1 <<< 7)
  | 7 => (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 6) ||| (1 <<< 8)
  | 8 => (1 <<< 4) ||| (1 <<< 5) ||| (1 <<< 7)
  | _ => 0

def expandB1 (activeMask r : Nat) : Nat :=
  let n0 := if (r &&& 1) != 0 then triMaskB1 0 else 0
  let n1 := if (r &&& 2) != 0 then triMaskB1 1 else 0
  let n2 := if (r &&& 4) != 0 then triMaskB1 2 else 0
  let n3 := if (r &&& 8) != 0 then triMaskB1 3 else 0
  let n4 := if (r &&& 16) != 0 then triMaskB1 4 else 0
  let n5 := if (r &&& 32) != 0 then triMaskB1 5 else 0
  let n6 := if (r &&& 64) != 0 then triMaskB1 6 else 0
  let n7 := if (r &&& 128) != 0 then triMaskB1 7 else 0
  let n8 := if (r &&& 256) != 0 then triMaskB1 8 else 0
  r ||| ((n0 ||| n1 ||| n2 ||| n3 ||| n4 ||| n5 ||| n6 ||| n7 ||| n8) &&& activeMask)

def reachB1 (activeMask initMask : Nat) : Nat :=
  let r0 := initMask &&& activeMask
  let r1 := expandB1 activeMask r0
  let r2 := expandB1 activeMask r1
  let r3 := expandB1 activeMask r2
  let r4 := expandB1 activeMask r3
  let r5 := expandB1 activeMask r4
  let r6 := expandB1 activeMask r5
  let r7 := expandB1 activeMask r6
  expandB1 activeMask r7

def hasLRPlusB1 (cfg : Nat) : Bool :=
  -- Left = {0,1,2} = mask 7; Right = {6,7,8} = mask 448
  let r := reachB1 cfg 7
  (r &&& 448) != 0

def hasTBMinusB1 (cfg : Nat) : Bool :=
  -- Minus mask = cfg ^^^ 511; Bottom = {0,3,6} = mask 73; Top = {2,5,8} = mask 292
  let minusMask := cfg ^^^ 511
  let r := reachB1 minusMask 73
  (r &&& 292) != 0

/-- Binary-tree range check over [lo, lo + 2^d) keeps kernel recursion depth at 9. -/
def checkTree : Nat → Nat → Bool
  | 0, c => hasLRPlusB1 c != hasTBMinusB1 c
  | d + 1, c => checkTree d c && checkTree d (c + (1 <<< d))

theorem B1_all512_duality : checkTree 9 0 = true := by
  decide

theorem checkTree_sound (d c : Nat) (h : checkTree d c = true) :
    ∀ x, c ≤ x → x < c + (1 <<< d) → hasLRPlusB1 x != hasTBMinusB1 x := by
  induction d generalizing c with
  | zero =>
    intro x h1 h2
    have hxeq : x = c := by omega
    subst hxeq
    exact h
  | succ k ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    intro x hlo hhi
    have hpow : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      rw [Nat.shiftLeft_succ]
      omega
    by_cases hmid : x < c + (1 <<< k)
    · exact ih c h.1 x hlo hmid
    · exact ih (c + (1 <<< k)) h.2 x (by omega) (by omega)

theorem B1_tri_crossing_duality (cfg : Nat) (h : cfg < 512) :
    hasLRPlusB1 cfg = !(hasTBMinusB1 cfg) := by
  have hd := checkTree_sound 9 0 B1_all512_duality cfg (Nat.zero_le cfg) h
  cases h1 : hasLRPlusB1 cfg <;> cases h2 : hasTBMinusB1 cfg <;> simp_all

-- ============================================================================
-- Section 4: Local Detour & Corner-Bridge Pivotality Gadgets on Z^2_*
-- ============================================================================

theorem detour4_no_T_shortcut :
    ∀ u ∈ [(0,0), (0,1), (1,1)],
      ∀ v ∈ [(2,0)],
        ¬ triAdj u v := by
  unfold triAdj
  intro u hu v hv h
  simp at hu hv
  rcases hu with rfl | rfl | rfl <;> subst hv <;> omega

theorem detour4_connected_before_e :
    triAdj (0, 0) (0, 1) ∧ triAdj (0, 1) (1, 1) := by
  unfold triAdj
  omega

theorem detour4_bridge_is_antiDiag :
    antiDiagAdj (1, 1) (2, 0) := by
  unfold antiDiagAdj
  omega

/-- Exact corner-bridge gadget for the topological corner case
    w_L = (-1, -1) in C_L, w_R = (0, 1) in C_R at top-left corner (0, 0) of D = [0,b]x[c,0]:
    Setting (0, 0) = -1, (0, -1) = +1, (1, 0) = +1 makes e = {(0, 1), (1, 0)} in E_-
    connect C_L = {(-1, -1)} to C_R = {(0, 1)} via (-1,-1) -T- (0,-1) -T- (1,0) -e- (0,1),
    while no T-edge or other E_- edge connects {(-1,-1), (0,-1), (1,0)} to (0, 1). -/
theorem corner_bridge_pivotality :
    triAdj (-1, -1) (0, -1) ∧
    triAdj (0, -1) (1, 0) ∧
    antiDiagAdj (1, 0) (0, 1) ∧
    ¬ triAdj (-1, -1) (0, 1) ∧
    ¬ antiDiagAdj (-1, -1) (0, 1) ∧
    ¬ triAdj (0, -1) (0, 1) ∧
    ¬ antiDiagAdj (0, -1) (0, 1) ∧
    ¬ triAdj (1, 0) (0, 1) := by
  unfold triAdj antiDiagAdj
  omega

end IsingMatchingCoexistence
