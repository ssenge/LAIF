import CycG
import U12T1_Gram
import U12XT20_Assembly

/-!
# Theorem 20. Descent through the canonical filtrations

The input metric is realized in E. The weighted embedding lattice lies in H.
The vector representing x is the horizontal lift of x minus the lift of (t,1).
A filtration query records the ranks and covolumes of its successive terms.
-/

noncomputable section
namespace U12W
open CycE U12XT20

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c k : ℕ}

structure Level (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  s : ℕ
  T : Filt H s
  cut : ℕ
  rank : ℕ → ℕ
  det : ℕ → ℝ
  j : ℕ
  nd : ℝ
  quotient : ℝ
  act : H →ₗ[ℤ] H
  canonical : (ℕ → Submodule ℤ H) → Prop

def Level.F (Q : Level H) := Q.T.F Q.cut

/-- Coordinates of Construction 11.13 of [1], indexed from the integer ring upwards. -/
structure Run (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c k : ℕ) where
  L : CycA.EucLat
  M : CycA.ModLat L c k
  emb : L.Λ →ₗ[ℤ] E
  metric : ∀ x, ‖emb x‖ ^ 2 = (L.B x x : ℝ)
  target : E
  ndmin : ℝ
  rho : ℝ
  w : ℝ
  lam : ℝ
  t : ℕ
  d : ℕ → ℕ
  p : ℕ → ℕ
  chain : IsChain c t d p
  horiz : E →ₗ[ℤ] H
  shift : H
  X : ℕ → Submodule ℤ H
  Q : ℕ → Level H
  points : Finset E

variable (R : Run E H c k) [FiniteDimensional ℝ H]

def Run.v (x : E) := R.horiz x - R.shift
def Run.D (i : ℕ) := LinearMap.range R.emb ⊓ (R.Q i).F.comap R.horiz
def Run.W (i : ℕ) := Submodule.span ℝ (R.D i : Set E)

/-- The squared covolume of an independent family is its Gram determinant. -/
def sqDet (L : CycA.EucLat) {s : ℕ} (v : Fin s → L.Λ) : ℝ :=
  ((U12T1.gramMat L v).det : ℝ)

/-- The minimum normalized determinant, expressed without taking roots.
A positive Gram determinant is equivalent to independence. -/
def Minimum (L : CycA.EucLat) (θ : ℝ) : Prop :=
  (∀ (s : ℕ), 0 < s → ∀ v : Fin s → L.Λ, 0 < sqDet L v → θ ^ (2*s) ≤ sqDet L v) ∧
  (∃ (s : ℕ), 0 < s ∧ ∃ v : Fin s → L.Λ, θ ^ (2*s) = sqDet L v)

/-- For conductors that are powers of two this is contained in [1, Definition 9.3,
Theorem 10.1, Corollary 10.8 and Corollary 11.4(a)]; for the other conductors it is our
own statement, with the canonical filtration as a primitive. It concerns lattices of rank at
least one. The first minimum is positive and bounds the determinants of lines and nonzero
kernels. Each canonical filtration has primitive terms and increasing semistable pieces.
Its isometric image is canonical. -/
def N1 : Prop :=
  0 < R.ndmin ∧
  Minimum R.L R.ndmin ∧
  ∀ i, i ≤ R.t →
    let q := R.Q i
    q.T.Good ∧ q.cut ≤ q.s ∧
    (∀ m, 1 ≤ m → m ≤ q.cut → 0 ≤ q.T.ν m ∧ q.T.ν m ≤ R.lam) ∧
    (∀ m, q.cut < m → m ≤ q.s → R.lam < q.T.ν m) ∧
    q.canonical q.T.F ∧ q.canonical (fun m => (q.T.F m).map q.act) ∧
    (1 ≤ q.j → 0 ≤ q.nd ∧ ∃ v : Fin (q.j * (R.d i).totient) → R.L.Λ,
      0 < sqDet R.L v ∧ q.nd ^ (2 * (q.j * (R.d i).totient)) = sqDet R.L v)

/-- Uniqueness of the canonical terms, [1, Definition 9.3 and Theorem 10.1] for conductors
that are powers of two and our own statement for the other conductors. -/
def N2 : Prop :=
  ∀ i, i ≤ R.t → ∀ A B, (R.Q i).canonical A → (R.Q i).canonical B → A = B

/-- [1, Lemma 10.5 (additivity) and Theorem 11.14, Step 1], and our own statement for the
other conductors. Covolumes multiply for the orthogonal quotient norm, including the quotient by D. -/
def E1 : Prop :=
  ∀ i, i ≤ R.t →
    let q := R.Q i
    q.rank 0 = 0 ∧ q.det 0 = 1 ∧
    (∀ m, m < q.cut → q.rank m ≤ q.rank (m+1) ∧
      q.det (m+1) = q.det m * q.T.ν (m+1) ^ (q.rank (m+1) - q.rank m)) ∧
    q.det q.cut = q.nd ^ (q.j * (R.d i).totient) * q.quotient

/-- [1, Proposition 11.8, Lemma 11.10(c) and Theorem 11.14, Step 2, (11.3)], and our own
statement for the other conductors. For a stable term, the image of z is
zero or has full rank and finite index. In the latter case the quotient metric
dominates the weighted ring metric. The kernel has real dimension j φ(d). -/
def E23 : Prop :=
  ∀ i, i ≤ R.t →
    let q := R.Q i
    let n := (R.d i).totient
    q.F.map q.act = q.F →
    Module.finrank ℝ (R.W i) = q.j * n ∧
    ((q.rank q.cut = q.j * n ∧ q.quotient = 1) ∨
     (q.rank q.cut = (q.j+1) * n ∧ (R.w * nu (R.d i)) ^ n ≤ q.quotient))

/-- [1, Construction 11.13 and Theorem 11.14, Steps 1 and 3].
The weighted norm, ring slices and successive intersections of the queries. -/
def Slices (J : ℕ) : Prop :=
  0 < R.w ∧ R.w ^ 2 = R.rho ^ 2 / J ∧
  0 ≤ R.lam ∧ R.lam ^ 2 = R.rho ^ 2 + R.w ^ 2 ∧
  (∀ x ∈ LinearMap.range R.emb, ‖R.v x‖ ^ 2 = ‖R.target - x‖ ^ 2 + R.w ^ 2 ∧
    ∀ i, i ≤ R.t → R.v x ∈ R.X i) ∧
  (R.Q R.t).T.F (R.Q R.t).s = R.X R.t ∧
  (∀ i, i < R.t → (R.Q i).T.F (R.Q i).s = (R.Q (i+1)).F ⊓ R.X i)

/-- [1, Theorem 11.14, Step 4]. Enumeration in the final term on the slice z = -1. -/
def Enumeration : Prop :=
  ∀ x, x ∈ R.points ↔ x ∈ LinearMap.range R.emb ∧
    R.v x ∈ (R.Q 0).F ∧ ‖R.v x‖ ≤ R.lam

def Window (γ : ℚ) (c : ℕ) (θ ρ : ℝ) : Prop :=
  0 < ρ ∧ (∃ q : ℚ, ρ ^ 2 = q) ∧ θ / γ ≤ ρ ∧
    vJ (Jleast γ c) / nu c ^ (1 / (Jleast γ c : ℝ)) * ρ < θ

/-- [1, Corollary 11.17] gives a radius ϱ ≥ ndmin/γ with ϱ² rational. The explicit form
below is our own statement: the arithmetic primitive compares powers and approximates θ² to
relative error δ/4, and the squared radius is rounded upwards. -/
def RadiusArithmetic (γ : ℚ) : Prop :=
  (∃ ρ, Window γ c R.ndmin ρ) →
  ∃ δ q : ℚ, 0 < (δ : ℝ) ∧ (δ : ℝ) ≤ 1 ∧
    vJ (Jleast γ c) ^ 2 * ((1 + (δ : ℝ)) * (1 + (δ : ℝ)/4)) <
      ((γ : ℝ) * nu c ^ (1 / (Jleast γ c : ℝ))) ^ 2 ∧
    R.ndmin ^ 2 * (1 - (δ : ℝ)/4) ≤ q ∧ (q : ℝ) ≤ R.ndmin ^ 2 * (1 + (δ : ℝ)/4) ∧
    0 ≤ R.rho ∧ R.rho ^ 2 = (((q * (1 + δ) / γ^2 : ℚ)) : ℝ)

theorem radius (γ : ℚ) (hγ : 1 < γ) (hc : 3 ≤ c) (h : N1 R)
    (a : RadiusArithmetic R γ) : Window γ c R.ndmin R.rho := by
  obtain ⟨δ, q, hd, hd1, hg, hlo, hhi, hr, hsq⟩ :=
    a (CycG.exists_radius γ hγ c hc R.ndmin h.1)
  have hγ' : (1 : ℝ) < γ := by exact_mod_cast hγ
  have hp : (0 : ℝ) < γ := by linarith
  have hθ := h.1
  have eq : R.rho ^ 2 * (γ : ℝ)^2 = (q : ℝ) * (1 + (δ : ℝ)) := by
    rw [hsq]
    push_cast
    field_simp
  have hl : R.ndmin / γ ≤ R.rho := by
    refine le_of_sq_le_sq ?_ hr
    rw [div_pow, div_le_iff₀ (by positivity), eq]
    calc
      _ ≤ R.ndmin ^ 2 * ((1 - (δ : ℝ)/4) * (1 + (δ : ℝ))) := by
        exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlo (by positivity)
  have hr' := lt_of_lt_of_le (div_pos hθ hp) hl
  refine ⟨hr', ⟨_, hsq⟩, hl, ?_⟩
  let v := vJ (Jleast γ c)
  let u := nu c ^ (1 / (Jleast γ c : ℝ))
  have hu : 0 < u := Real.rpow_pos_of_pos (nu_pos c) _
  change v / u * R.rho < R.ndmin
  rw [div_mul_eq_mul_div, div_lt_iff₀ hu]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [← mul_lt_mul_iff_of_pos_right (show 0 < (γ : ℝ)^2 by positivity)]
  calc
    (v * R.rho)^2 * (γ : ℝ)^2 = v^2 * ((q : ℝ) * (1 + (δ : ℝ))) := by
      rw [mul_pow, mul_assoc, eq]
    _ ≤ v^2 * ((R.ndmin ^ 2 * (1 + (δ : ℝ)/4)) * (1 + (δ : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhi (by positivity)) (sq_nonneg _)
    _ = R.ndmin ^ 2 * (v^2 * ((1 + (δ : ℝ)) * (1 + (δ : ℝ)/4))) := by ring
    _ < R.ndmin ^ 2 * ((γ : ℝ) * u)^2 := mul_lt_mul_of_pos_left hg (by positivity)
    _ = _ := by ring

theorem line_bound (h : N1 R) (x : E) (hx : x ∈ LinearMap.range R.emb) (hne : x ≠ 0) :
    R.ndmin ≤ ‖x‖ := by
  obtain ⟨y, rfl⟩ := hx
  have he : sqDet R.L (fun _ : Fin 1 => y) = ‖R.emb y‖ ^ 2 := by
    rw [sqDet, Matrix.det_fin_one, R.metric] <;> rfl
  have hp : 0 < sqDet R.L (fun _ : Fin 1 => y) := by
    rw [he]
    exact pow_pos (norm_pos_iff.mpr hne) _
  have hb := h.2.1.1 1 one_pos _ hp
  rw [he, mul_one] at hb
  exact le_of_sq_le_sq hb (norm_nonneg _)

theorem stable (h : N1 R) (u : N2 R) (i : ℕ) (hi : i ≤ R.t) :
    (R.Q i).F.map (R.Q i).act = (R.Q i).F := by
  obtain ⟨_, _, _, _, ha, hb, _⟩ := h.2.2 i hi
  exact congrFun (u i hi _ _ hb ha) (R.Q i).cut

theorem det_le (h : N1 R) (e : E1 R) (hl : 0 ≤ R.lam) (i : ℕ) (hi : i ≤ R.t) :
    (R.Q i).det (R.Q i).cut ≤ R.lam ^ (R.Q i).rank (R.Q i).cut := by
  let q := R.Q i
  obtain ⟨hr, hd, hs, _⟩ := e i hi
  obtain ⟨_, _, hν, _⟩ := h.2.2 i hi
  suffices ∀ m, m ≤ q.cut → q.det m ≤ R.lam ^ q.rank m from this _ le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    change (R.Q i).det 0 ≤ R.lam ^ (R.Q i).rank 0
    rw [hr, hd, pow_zero]
  | succ m ih =>
    intro hm
    obtain ⟨hstep, eq⟩ := hs m hm
    obtain ⟨ha, hb⟩ := hν (m+1) (by omega) hm
    calc
      q.det (m+1) = q.det m * q.T.ν (m+1) ^ (q.rank (m+1) - q.rank m) := eq
      _ ≤ R.lam ^ q.rank m * R.lam ^ (q.rank (m+1) - q.rank m) :=
        mul_le_mul (ih (Nat.le_of_succ_le hm)) (pow_le_pow_left₀ ha hb _)
          (pow_nonneg ha _) (pow_nonneg hl _)
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hstep]

theorem small_kernel {J : ℕ} (hc : 3 ≤ c) (hJ : 1 ≤ J) (hρ : 0 < R.rho)
    (gap : vJ J * R.rho < R.ndmin * nu c ^ (1 / (J : ℝ)))
    (h : N1 R) (u : N2 R) (e : E1 R) (b : E23 R) (a : Slices R J)
    (i : ℕ) (hi : i ≤ R.t) :
    (R.Q i).j ≤ J - 1 ∧ (R.Q i).rank (R.Q i).cut ≤ J * (R.d i).totient := by
  let q := R.Q i
  let n := (R.d i).totient
  have hn : 0 < n := Nat.totient_pos.mpr (R.chain.pos (by omega) hi)
  obtain ⟨hw, hw2, hl, hl2, _⟩ := a
  have hl' : R.lam ^ 2 = R.rho ^ 2 * (((J : ℝ) + 1) / J) := by
    have hj0 : (0 : ℝ) < J := by exact_mod_cast hJ
    rw [hl2, hw2]
    field_simp
    <;> ring
  have hd : q.nd ^ (q.j * n) * q.quotient ≤ R.lam ^ q.rank q.cut :=
    (e i hi).2.2.2.ge.trans (det_le R h e hl i hi)
  have cases' := (b i hi (stable R h u i hi)).2
  have hj : q.j ≤ J - 1 := by
    by_contra! hbig
    have hge : J ≤ q.j := by omega
    obtain ⟨hnd, v, hv, heq⟩ := (h.2.2 i hi).2.2.2.2.2.2 (hJ.trans hge)
    have hdim : 0 < q.j * n := Nat.mul_pos (hJ.trans hge) hn
    have hmin : R.ndmin ≤ q.nd := by
      have hh := h.2.1.1 _ hdim v hv
      rw [← heq] at hh
      exact le_of_pow_le_pow_left₀ (Nat.mul_pos (by decide : 0 < 2) hdim).ne' hnd hh
    have bad : q.nd * nu c ^ (1 / (J : ℝ)) ≤ vJ J * R.rho := by
      rcases cases' with ⟨hr, he⟩ | ⟨hr, he⟩
      · change q.rank q.cut = q.j * n at hr
        change q.quotient = 1 at he
        rw [hr, he, mul_one] at hd
        have hle : q.nd ≤ R.lam :=
          le_of_pow_le_pow_left₀ (Nat.mul_pos (hJ.trans hge) hn).ne' hl hd
        exact caseA hJ hnd hρ hl' hle (nu_pos c) (nu_le_one c)
      · change q.rank q.cut = (q.j + 1) * n at hr
        rw [hr, pow_mul R.lam] at hd
        have key : q.nd ^ q.j * R.w * nu (R.d i) ≤ R.lam ^ (q.j+1) := by
          apply le_of_pow_le_pow_left₀ hn.ne' (pow_nonneg hl _)
          rw [mul_assoc, mul_pow, ← pow_mul]
          exact (mul_le_mul_of_nonneg_left he (pow_nonneg hnd _)).trans hd
        exact caseB1 hJ hge hnd hρ hw hw2 hl hl' (nu_pos c) (nu_le_one c)
          (chain_nu_ge R.chain (by omega) hi) key
    exact gap.not_ge ((mul_le_mul_of_nonneg_right hmin
      (Real.rpow_nonneg (nu_pos c).le _)).trans bad)
  refine ⟨hj, ?_⟩
  rcases cases' with ⟨hr, _⟩ | ⟨hr, _⟩
  · exact hr.le.trans (Nat.mul_le_mul_right _ (show q.j ≤ J by omega))
  · exact hr.le.trans (Nat.mul_le_mul_right _ (show q.j + 1 ≤ J by omega))

/-- The rank charged for a query is the top rank or the kernel rank after
restriction of scalars plus one generator of the lower ring. -/
def Run.queryRank (i : ℕ) :=
  if i < R.t then (R.Q (i+1)).j * ((R.d (i+1)).totient / (R.d i).totient) + 1
  else k + 1

theorem query_le {J : ℕ} (hc : 3 ≤ c)
    (hj : ∀ i, i ≤ R.t → (R.Q i).j ≤ J - 1) (i : ℕ) :
    R.queryRank i ≤ kstar k c J := by
  unfold Run.queryRank
  split
  next hi =>
    have hdeg := (lemma19b_degree R.chain (by omega) (i := i+1) (by omega) hi).2
    simp only [Nat.add_sub_cancel] at hdeg
    have hp := Nat.totient_pos.mpr (R.chain.pos (by omega) (show i ≤ R.t by omega))
    have he : (R.d (i+1)).totient / (R.d i).totient ≤ bigP c :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hdeg) hp
    exact (CycG.query_rank_le k c J _ _ (hj (i+1) hi) he).2.1
  next => exact le_max_left _ _


theorem exact_points {J : ℕ} (h : N1 R) (a : Slices R J) (en : Enumeration R)
    (hρ : 0 < R.rho) (x : E) :
    x ∈ R.points ↔ x ∈ LinearMap.range R.emb ∧ ‖R.target - x‖ ≤ R.rho := by
  obtain ⟨_, _, hl, he, hx, ht, hs⟩ := a
  rw [en x]
  constructor
  · rintro ⟨hm, _, hn⟩
    refine ⟨hm, le_of_sq_le_sq ?_ hρ.le⟩
    linarith [(hx x hm).1, pow_le_pow_left₀ (norm_nonneg _) hn 2]
  rintro ⟨hm, hn⟩
  obtain ⟨hv, hvx⟩ := hx x hm
  have hvn : ‖R.v x‖ ≤ R.lam := by
    refine le_of_sq_le_sq ?_ hl
    linarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  have keep : ∀ i, i ≤ R.t → R.v x ∈ (R.Q i).F := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      obtain ⟨hg, hcut, _, hgap, _⟩ := h.2.2 R.t le_rfl
      refine hg.short_mem hcut hgap ?_ hvn
      rw [ht]
      exact hvx _ le_rfl
    | of_succ i hi ih =>
      obtain ⟨hg, hcut, _, hgap, _⟩ := h.2.2 i hi.le
      refine hg.short_mem hcut hgap ?_ hvn
      rw [hs i hi]
      exact ⟨ih, hvx i hi.le⟩
  exact ⟨hm, keep 0 (Nat.zero_le _), hvn⟩

theorem base_degree : (R.d 0).totient = 1 := by
  have hb := R.chain.base
  rcases (show R.d 0 = 1 ∨ R.d 0 = 2 by omega) with h | h <;>
    rw [h] <;> first | exact Nat.totient_one | exact Nat.totient_two

variable [FiniteDimensional ℝ E]

theorem packed (γ : ℚ) (hγ : 1 < γ) (hc : 3 ≤ c) (h : N1 R) (u : N2 R)
    (b : E23 R) (en : Enumeration R) (hρ : 0 < R.rho)
    (gap : vJ (Jleast γ c) * R.rho < R.ndmin * nu c ^ (1 / (Jleast γ c : ℝ)))
    (hj : (R.Q 0).j ≤ Jleast γ c - 1)
    (ok : ∀ x, x ∈ R.points ↔ x ∈ LinearMap.range R.emb ∧ ‖R.target - x‖ ≤ R.rho) :
    (R.points.card : ℝ) ≤ listBound γ c := by
  have hd := (b 0 (Nat.zero_le _) (stable R h u 0 (Nat.zero_le _))).1
  rw [base_degree R, mul_one] at hd
  have center : ∃ y, ∀ x ∈ R.points, x - y ∈ R.W 0 := by
    rcases R.points.eq_empty_or_nonempty with hem | ⟨y, hy⟩
    · exact ⟨0, by simp [hem]⟩
    refine ⟨y, fun x hx => Submodule.subset_span ?_⟩
    refine ⟨(LinearMap.range R.emb).sub_mem ((ok x).mp hx).1 ((ok y).mp hy).1, ?_⟩
    change R.horiz (x - y) ∈ (R.Q 0).F
    have hm := (R.Q 0).F.sub_mem ((en x).mp hx).2.1 ((en y).mp hy).2.1
    rw [show R.horiz (x - y) = R.v x - R.v y by unfold Run.v; rw [map_sub]; abel]
    exact hm
  obtain ⟨y, hy⟩ := center
  refine theorem20_list_bound γ hγ c hc (R.W 0) (hd.le.trans hj) y R.target R.points
    hρ gap hy (fun x hx => ((ok x).mp hx).2) ?_
  intro x hx z hz hxz
  exact line_bound R h _ ((LinearMap.range R.emb).sub_mem ((ok x).mp hx).1 ((ok z).mp hz).1)
    (sub_ne_zero.mpr hxz)

end U12W
