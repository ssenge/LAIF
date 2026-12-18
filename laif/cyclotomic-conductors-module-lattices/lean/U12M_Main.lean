import U12M_Cost
import U12W_Example
import U12XT10_Thm10
import Targets.Common2

/-!
# Theorem 10(a) for every rational γ₀ > 1

Lean: cost model with named primitive costs. The primitives are exact arithmetic
including radius selection, comparison and output, canonical filtration with
the quantum multiplier, Gram-Schmidt with basis reduction and enumeration
with a squared norm test at each leaf. The first filtration supplies a basis
attaining the minimum normalized determinant.

In the weighted coordinates of Λ_A the zero syndrome has target zero.
For syndrome u, a lift z translates the lattice to the solution coset.
The solution associated to the lattice point x is z minus x.
-/

noncomputable section
namespace U12M
open CycE U12W U12XT10

set_option maxHeartbeats 800000

/-- The window of Theorem 10 with λ_q = ω^(d/k) q^(m/k). -/
def Band (γ η : ℚ) (c q d m : ℕ) (ω ρ : ℝ) : Prop :=
  let V := nu c * lamq ω q d m (d+m)
  0 < ρ ∧ (∃ r : ℚ, ρ ^ 2 = r) ∧
  Real.exp (-(η : ℝ) / 3) * V ≤ (γ : ℝ) * ρ ∧
  (γ : ℝ) * ρ ≤ Real.exp (-(η : ℝ) / 4) * V

theorem band_exists {γ η : ℚ} {c q d m : ℕ} {ω : ℝ}
    (hγ : 1 < γ) (hη : 0 < η) (hq : 2 ≤ q) (hω : 1 ≤ ω) :
    ∃ ρ, Band γ η c q d m ω ρ := by
  have hg : (1 : ℝ) < γ := by exact_mod_cast hγ
  have hg' : (0 : ℝ) < γ := by linarith
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hv := mul_pos (nu_pos c) (lamq_pos ω q d m (d+m) (by linarith) hq')
  obtain ⟨ρ, r, hr, lo, hi⟩ := exists_rho η γ _ he hg' hv
  exact ⟨ρ, pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) hv).trans_le lo) hg'.le,
    ⟨r, hr⟩, lo, hi⟩

/-- Normalized determinant of a sublattice in the input coordinates. -/
def nd (L : CycA.EucLat) (W : Submodule ℤ L.Λ) : ℝ :=
  (U12T1.gramDet L W : ℝ) ^ (((2 * Module.finrank ℤ W : ℕ) : ℝ)⁻¹)

/-- The attaining family of a positive minimum is a basis of a nonzero sublattice. -/
theorem attained {L : CycA.EucLat} {θ : ℝ} (ht : 0 < θ) (hm : Minimum L θ) :
    ∃ W : Submodule ℤ L.Λ, W ≠ ⊥ ∧ nd L W = θ := by
  obtain ⟨s, hs, v, he⟩ := hm.2
  have hp : 0 < sqDet L v := by rw [← he]; exact pow_pos ht _
  have hn : (U12T1.gramMat L v).det ≠ 0 := by
    intro hz
    simp [sqDet, hz] at hp
  let f : L.Λ →ₗ[ℤ] (Fin s → ℚ) :=
    LinearMap.pi (fun i => (L.B.flip (v i)))
  have hi : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp f
    exact (Matrix.linearIndependent_rows_of_det_ne_zero hn).restrict_scalars' ℤ
  let W := Submodule.span ℤ (Set.range v)
  let b : Module.Basis (Fin s) ℤ W := Module.Basis.span hi
  refine ⟨W, ?_, ?_⟩
  · intro hz
    let i : Fin s := ⟨0, hs⟩
    have hmem : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
    rw [hz, Submodule.mem_bot] at hmem
    exact hi.ne_zero i hmem
  · have hr : Module.finrank ℤ W = s := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hb : (fun i => (b i : L.Λ)) = v := by
      funext i
      exact Module.Basis.coe_span_apply hi i
    unfold nd
    rw [hr, U12T1.gramDet_eq W b, U12T1.gramB, hb]
    change sqDet L v ^ (((2 * s : ℕ) : ℝ)⁻¹) = θ
    rw [← he]
    exact Real.pow_rpow_inv_natCast ht.le (by omega)

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c k : ℕ}

/-- The list in weighted solution coordinates after the final radius test. -/
def solutions (R : Run E H c k) (ρ : ℝ) : Finset E := by
  classical
  exact (R.points.filter (fun x => ‖R.target - x‖ ≤ ρ)).image (fun x => R.target - x)

/-- A list of every solution in the ball or a minimum sublattice. -/
def Answer (R : Run E H c k) (γ : ℚ) (ρ : ℝ) : Prop :=
  (R.ndmin ≤ (γ : ℝ) * ρ ∧
    ∃ W : Submodule ℤ R.L.Λ, W ≠ ⊥ ∧ nd R.L W = R.ndmin ∧ nd R.L W ≤ (γ : ℝ) * ρ) ∨
  ((γ : ℝ) * ρ < R.ndmin ∧
    (∀ y, y ∈ solutions R ρ ↔ R.target - y ∈ LinearMap.range R.emb ∧ ‖y‖ ≤ ρ) ∧
    ((solutions R ρ).card : ℝ) ≤ listBound γ c ∧
    (2 < (γ : ℝ) * nu c → (solutions R ρ).card ≤ 1))

theorem restrict_ball (R : Run E H c k) (ρ : ℝ) (hr : ρ ≤ R.rho)
    (ok : ∀ x, x ∈ R.points ↔ x ∈ LinearMap.range R.emb ∧ ‖R.target - x‖ ≤ R.rho) :
    (∀ y, y ∈ solutions R ρ ↔ R.target - y ∈ LinearMap.range R.emb ∧ ‖y‖ ≤ ρ) ∧
    (solutions R ρ).card ≤ R.points.card := by
  classical
  unfold solutions
  refine ⟨?_, Finset.card_image_le.trans (Finset.card_filter_le _ _)⟩
  intro y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx', hnorm⟩ := Finset.mem_filter.mp hx
    rw [sub_sub_cancel]
    exact ⟨((ok x).mp hx').1, hnorm⟩
  · rintro ⟨hy, hn⟩
    refine ⟨R.target - y, Finset.mem_filter.mpr ⟨(ok _).mpr ⟨hy, ?_⟩, ?_⟩, sub_sub_cancel _ _⟩
    · rw [sub_sub_cancel]
      exact hn.trans hr
    · rw [sub_sub_cancel]
      exact hn

/-- At target zero the solution coset is the lattice itself. -/
theorem zero_target {R : Run E H c k} {γ : ℚ} {ρ : ℝ}
    (hz : R.target = 0) (ans : Answer R γ ρ) (hg : (γ : ℝ) * ρ < R.ndmin) :
    ∀ x, x ∈ solutions R ρ ↔ x ∈ LinearMap.range R.emb ∧ ‖x‖ ≤ ρ := by
  have ok := (ans.resolve_left (fun h => hg.not_ge h.1)).2.1
  intro x
  simpa only [hz, zero_sub, Submodule.neg_mem_iff] using ok x

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

/-- [1, Section 10, Theorem 10.7, Construction 11.13, Theorem 11.14,
Corollary 11.17 and Theorem A]. Filtration, slice, arithmetic and cost
conditions for the quantum decoder at γ. -/
def Primitives (R : Run E H c k) (L : Ledger) (γ : ℚ) (C β : ℕ) : Prop :=
  let J := Jleast γ c
  N1 R ∧ N2 R ∧ E1 R ∧ E23 R ∧ RadiusArithmetic R γ ∧ Slices R J ∧ Enumeration R ∧
  (∀ i, i < R.t+2 → BitEstimates C (dim c k) J β (L.call i).size) ∧
  ArithmeticCost L C (dim c k) J β R.t ∧
  GramSchmidtCost L C (dim c k) J R.t ∧
  FiltrationCost L C (dim c k) J R.t (factor true C c k J) c
    (kstar k c J) R.rankAt R.conductorAt ∧
  EnumerationCost L C (dim c k) J β R.lastRank

def exponent (C : ℕ) (hC : 1 ≤ C) := Classical.choose (uniform_cost C hC)

/-- The rank, query and time bounds, including the specialization J = 1. -/
def Bounds (R : Run E H c k) (L : Ledger) (γ : ℚ) (C β D : ℕ) : Prop :=
  let J := Jleast γ c
  let K := kstar k c J
  Good γ c J ∧ (∀ j, Good γ c j → J ≤ j) ∧
  K = max (k+1) ((J-1) * bigP c + 1) ∧
  (2 < (γ : ℝ) * nu c → J = 1 ∧ K = k+1 ∧ listBound γ c = 1) ∧
  R.t + 2 ≤ Nat.log 2 c + 2 ∧
  (∀ i, i < R.t+2 → R.conductorAt i ∣ c ∧ R.rankAt i ≤ K) ∧
  L.time R.t R.lastRank ≤ budget D (U12W.m C c k J) β

/-- Theorem 20 at γ₀ with the final test at any prescribed radius ρ. -/
theorem decode (γ : ℚ) (hγ : 1 < γ) (hc : 3 ≤ c)
    (R : Run E H c k) (L : Ledger) (C β : ℕ) (hC : 1 ≤ C) (hβ : 1 ≤ β)
    (prim : Primitives R L γ C β) :
    Bounds R L γ C β (exponent C hC) ∧ ∀ ρ, Answer R γ ρ := by
  obtain ⟨h, u, e, b, ar, a, en, bits, ac, gs, fc, ec⟩ := prim
  obtain ⟨good, least, _, _, hj, _, hm, win, ok, card, one, _, ht, queries, cost⟩ :=
    U12W.theorem20 γ hγ hc R L true C β hC h u e b ar a en bits ac gs fc ec
  have htime := Classical.choose_spec (uniform_cost C hC) c k (Jleast γ c) β hc hβ hj
  refine ⟨⟨good, least, rfl, ?_, ht, queries, cost.trans htime⟩, ?_⟩
  · intro h2
    have hj1 := (one h2).1
    refine ⟨hj1, ?_, ?_⟩
    · rw [kstar, hj1, Nat.sub_self, zero_mul, zero_add]
      exact max_eq_left (by omega)
    · simp [listBound, hj1]
  · intro ρ
    rcases le_or_gt R.ndmin ((γ : ℝ) * ρ) with hsmall | hlarge
    · obtain ⟨W, hw, hd⟩ := attained h.1 hm
      exact Or.inl ⟨hsmall, W, hw, hd, hd.le.trans hsmall⟩
    · have hp : (1 : ℝ) < γ := by exact_mod_cast hγ
      have hr : ρ ≤ R.rho := by
        refine le_trans ?_ win.2.2.1
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < γ), mul_comm]
        exact hlarge.le
      obtain ⟨hy, hcard⟩ := restrict_ball R ρ hr ok
      exact Or.inr ⟨hlarge, hy, (Nat.cast_le.mpr hcard).trans card,
        fun h2 => hcard.trans (one h2).2⟩

open Targets

section Coordinates
variable [NeZero c] {d m q : ℕ}

/-- The weighted Euclidean realization of the congruence kernel and its target. -/
def Coordinates (R : Run E H c (d+m)) (q : ℕ) (ω : ℝ)
    (A : Matrix (Fin m) (Fin d) (Rq c q))
    (ι : (Fin (d+m) → Rc c) →ₗ[ℤ] E) (z : Fin (d+m) → Rc c) : Prop :=
  Function.Injective ι ∧ R.target = ι z ∧
  LinearMap.range R.emb = ((LamA c q d m A).restrictScalars ℤ).map ι ∧
  ∀ x, ‖ι x‖ = Real.sqrt (hipW c (wOm d m ω) (fun i => (x i : Kc c)) (fun i => (x i : Kc c)))

/-- The output in the coordinates (s,e) of the matrix problem.
For the zero lift the points of the ball are precisely the short kernel vectors. -/
def PairOutput (R : Run E H c (d+m)) (q : ℕ) (ω : ℝ) (γ : ℚ) (ρ : ℝ) : Prop :=
  ∀ (A : Matrix (Fin m) (Fin d) (Rq c q))
    (ι : (Fin (d+m) → Rc c) →ₗ[ℤ] E) (z : Fin (d+m) → Rc c),
    Coordinates R q ω A ι z →
    (∃ W : Submodule ℤ R.L.Λ, W ≠ ⊥ ∧ nd R.L W ≤ (γ : ℝ) * ρ ∧
      ∀ w ∈ W, ∃ x ∈ LamA c q d m A, ι x = R.emb w) ∨
    (∃ S : Finset (Fin (d+m) → Rc c),
      (∀ x, x ∈ S ↔ LamAmap c q d m A x = LamAmap c q d m A z ∧
        Real.sqrt (hipW c (wOm d m ω) (fun i => (x i : Kc c)) (fun i => (x i : Kc c))) ≤ ρ) ∧
      (S.card : ℝ) ≤ listBound γ c ∧ (2 < (γ : ℝ) * nu c → S.card ≤ 1))

theorem pair_output {R : Run E H c (d+m)} {γ : ℚ} {ρ : ℝ} (ω : ℝ)
    (ans : Answer R γ ρ) : PairOutput R q ω γ ρ := by
  classical
  rintro A ι z ⟨hinj, hz, hr, hnorm⟩
  rcases ans with ⟨_, W, hw, _, hd⟩ | ⟨_, ok, hcard, h1⟩
  · left
    refine ⟨W, hw, hd, ?_⟩
    intro w _
    have h : R.emb w ∈ LinearMap.range R.emb := ⟨w, rfl⟩
    rw [hr] at h
    exact h
  · right
    let S := (solutions R ρ).preimage ι hinj.injOn
    have hs : S.card ≤ (solutions R ρ).card := by
      unfold S
      rw [Finset.card_preimage]
      exact Finset.card_filter_le _ _
    refine ⟨S, ?_, (Nat.cast_le.mpr hs).trans hcard, fun h => hs.trans (h1 h)⟩
    intro x
    have he : R.target - ι x ∈ LinearMap.range R.emb ↔
        LamAmap c q d m A x = LamAmap c q d m A z := by
      rw [hz, ← map_sub, hr]
      constructor
      · rintro ⟨y, hy, heq⟩
        have hy' : LamAmap c q d m A y = 0 := hy
        rw [hinj heq, map_sub, sub_eq_zero] at hy'
        exact hy'.symm
      · intro h
        refine ⟨z - x, ?_, rfl⟩
        change LamAmap c q d m A (z - x) = 0
        rw [map_sub, h, sub_self]
    unfold S
    rw [Finset.mem_preimage, ok, he, hnorm]

end Coordinates

open MeasureTheory

/-- Recovery includes uniqueness whenever γ > 2. -/
def Recovered (R : Run E H c k) (γ : ℚ) (ρ : ℝ) (x : E) : Prop :=
  (γ : ℝ) * ρ < R.ndmin ∧ x ∈ solutions R ρ ∧
  ((solutions R ρ).card : ℝ) ≤ listBound γ c ∧
  (2 < (γ : ℝ) → solutions R ρ = {x})

theorem recovered_of_small {R : Run E H c k} {γ : ℚ} {ρ : ℝ} {x : E}
    (h : N1 R) (ans : Answer R γ ρ) (hr : 0 < ρ)
    (hx : R.target - x ∈ LinearMap.range R.emb) (hn : ‖x‖ ≤ ρ)
    (hg : (γ : ℝ) * ρ < R.ndmin) : Recovered R γ ρ x := by
  obtain ⟨_, ok, card, _⟩ := ans.resolve_left (fun h => hg.not_ge h.1)
  have hmem := (ok x).mpr ⟨hx, hn⟩
  refine ⟨hg, hmem, card, ?_⟩
  intro h2
  ext y
  rw [Finset.mem_singleton]
  refine ⟨fun hy => ?_, fun e => by rw [e]; exact hmem⟩
  obtain ⟨hy', hy''⟩ := (ok y).mp hy
  by_contra hne
  have hm : y - x ∈ LinearMap.range R.emb := by
    rw [show y - x = (R.target - x) - (R.target - y) by abel]
    exact Submodule.sub_mem _ hx hy'
  have hl := line_bound R h _ hm (sub_ne_zero.mpr hne)
  linarith [norm_sub_le y x, mul_lt_mul_of_pos_right h2 hr]

/-- The small ratio implication for samples from the solution cosets.
The three exceptional sets are those of Proposition 12.7 of [1], the
one-sided tail estimate and the coefficient bound. -/
def Recovery (γ η : ℚ) (c q d m : ℕ) (ω ρ : ℝ) (C β : ℕ) : Prop :=
  let k := d + m
  let n := c.totient
  let N := ((k * n : ℕ) : ℝ)
  let V := nu c * lamq ω q d m k
  let w := wq c q
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → Run E H c k) (L : Ω → Ledger) (x : Ω → E)
    (τ σ α B p S ES : ℝ) (SX : Ω → ℝ) (bad : Set Ω),
    (∀ i, Primitives (R i) (L i) γ C β) →
    (∀ i, (R i).target - x i ∈ LinearMap.range (R i).emb) →
    0 < k → 0 < τ → 0 < σ → 0 < B → σ = α * q →
    α ≤ nu c * (q : ℝ) ^ (-(d : ℝ) / k) /
      ((2 : ℝ) ^ (η : ℝ) * γ * τ * Real.sqrt N) →
    ES ≤ N * σ ^ 2 → S ≤ 3 * Real.exp (2 * (w : ℝ)) * Real.log (2 * (q : ℝ)) →
    RingTransferProp127 μ {i | (R i).ndmin ≤ Real.exp (-(η : ℝ) / 5) * V} k n η S →
    OneSidedTail μ SX ES ((η : ℝ) / Real.sqrt 2 * N * σ ^ 2) (B ^ 2 * σ ^ 2) (k*n) →
    CoefficientBound μ bad p → (∀ i, i ∉ bad → ‖x i‖ ≤ τ * Real.sqrt (SX i)) →
    μ {i | ¬ Recovered (R i) γ ρ (x i)} ≤
      ENNReal.ofReal (7 * Real.exp (2 * (w : ℝ)) * (3 / 2) ^ k * Real.log (2 * (q : ℝ)) *
        Real.exp (-(η : ℝ) / 5 * n)) +
      ENNReal.ofReal (Real.exp (-((η : ℝ) ^ 2 * N / B ^ 4))) + ENNReal.ofReal p

theorem recovery {γ η : ℚ} {q d m C β : ℕ} {ω ρ : ℝ}
    (hγ : 1 < γ) (hη : 0 < η) (hc : 3 ≤ c) (hq : 2 ≤ q) (hω : 1 ≤ ω)
    (hC : 1 ≤ C) (hβ : 1 ≤ β) (band : Band γ η c q d m ω ρ) :
    Recovery (E := E) (H := H) γ η c q d m ω ρ C β := by
  let k := d + m
  let n := c.totient
  let N := ((k * n : ℕ) : ℝ)
  let V := nu c * lamq ω q d m k
  let w := wq c q
  simp only [Recovery]
  intro Ω inst μ R L x τ σ α B p S ES SX bad prim hx hk ht hs hb hα small hes hS hP hT hB hnorm
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have hg1 : (1 : ℝ) < γ := by exact_mod_cast hγ
  have hg : (0 : ℝ) < γ := by linarith
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hn : 0 < n := Nat.totient_pos.mpr (by omega)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hk hn)
  have hv : 0 < V := mul_pos (nu_pos c) (lamq_pos ω q d m k (by linarith) hq0)
  let low := {i | (R i).ndmin ≤ Real.exp (-(η : ℝ) / 5) * V}
  let tail := {i | (η : ℝ) / Real.sqrt 2 * N * σ ^ 2 ≤ SX i - ES}
  have sub : {i | ¬ Recovered (R i) γ ρ (x i)} ⊆ low ∪ tail ∪ bad := by
    intro i hi
    by_contra hout
    simp only [Set.mem_union, not_or] at hout
    obtain ⟨⟨hl, hu⟩, hbad⟩ := hout
    change ¬ (R i).ndmin ≤ Real.exp (-(η : ℝ) / 5) * V at hl
    change ¬ (η : ℝ) / Real.sqrt 2 * N * σ ^ 2 ≤ SX i - ES at hu
    have ans := (decode γ hγ hc (R i) (L i) C β hC hβ (prim i)).2 ρ
    apply hi
    refine recovered_of_small (prim i).1 ans band.1 (hx i) ?_ ?_
    · have hsum := step3_sum η N σ ES (SX i) hes (not_le.mp hu)
      have hsq := Real.sqrt_le_sqrt hsum.le
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le] at hsq
      have hnorm' : ‖x i‖ ≤ τ * Real.sqrt (1 + (η : ℝ) / Real.sqrt 2) * Real.sqrt N * σ := by
        simpa only [mul_assoc] using (hnorm i hbad).trans (mul_le_mul_of_nonneg_left hsq ht.le)
      have hσ : σ ≤ nu c * (q : ℝ) ^ ((m : ℝ) / k) /
          ((2 : ℝ) ^ (η : ℝ) * γ * τ * Real.sqrt N) := by
        rw [hα]
        refine (mul_le_mul_of_nonneg_right small hq0.le).trans (le_of_eq ?_)
        have eq : (q : ℝ) ^ (-(d : ℝ) / k) * q = (q : ℝ) ^ ((m : ℝ) / k) := by
          rw [← q_one_sub q d m k rfl hk hq0, ← Real.rpow_add_one hq0.ne']
          congr 1
          ring
        rw [div_mul_eq_mul_div, mul_assoc, eq]
      have chain := step4_chain η γ τ (nu c) ((q : ℝ) ^ ((m : ℝ) / k))
        (lamq ω q d m k) σ ‖x i‖ N he hg ht (nu_pos c) (by positivity)
        (qpow_le_lamq ω q d m k hω hq0) hN hnorm' hσ
      refine chain.le.trans ?_
      rw [div_le_iff₀ hg, mul_assoc, mul_comm ρ]
      exact band.2.2.1
    · exact band.2.2.2.trans_lt ((mul_lt_mul_of_pos_right
        (Real.exp_lt_exp.mpr (by linarith : -(η : ℝ) / 4 < -(η : ℝ) / 5)) hv).trans (not_le.mp hl))
  have ha : μ low ≤ ENNReal.ofReal (7 * Real.exp (2 * (w : ℝ)) * (3 / 2) ^ k *
      Real.log (2 * (q : ℝ)) * Real.exp (-(η : ℝ) / 5 * n)) := by
    unfold RingTransferProp127 at hP
    exact hP.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (step2_const k w q S hq2 hS) (Real.exp_pos _).le))
  have ht' : μ tail ≤ ENNReal.ofReal (Real.exp (-((η : ℝ) ^ 2 * N / B ^ 4))) := by
    unfold OneSidedTail at hT
    rw [hoeffding_exponent η N σ B hN hs hb] at hT
    exact hT
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add ha ht')) hB))

/-- Theorem 10(a) for every conductor c ≥ 3 and rational γ₀ > 1.
The radius depends only on the numerical parameters. The bounds and
the two possible outputs hold simultaneously for every admissible run.
The rank bound reduces to k+1 when γ₀ ν_c > 2. -/
theorem theorem10a [NeZero c] (γ η : ℚ) (hγ : 1 < γ) (hη : 0 < η ∧ η ≤ 1)
    (hc : 3 ≤ c) (q d m : ℕ) (hq : 2 ≤ q) (ω : ℝ) (hω : 1 ≤ ω)
    (C β : ℕ) (hC : 1 ≤ C) (hβ : 1 ≤ β) :
    ∃ ρ : ℝ, Band γ η c q d m ω ρ ∧ Recovery (E := E) (H := H) γ η c q d m ω ρ C β ∧
      ∀ (R : Run E H c (d+m)) (L : Ledger), Primitives R L γ C β →
        Bounds R L γ C β (exponent C hC) ∧ Answer R γ ρ ∧ PairOutput R q ω γ ρ ∧
        (R.target = 0 → (γ : ℝ) * ρ < R.ndmin →
          ∀ x, x ∈ solutions R ρ ↔ x ∈ LinearMap.range R.emb ∧ ‖x‖ ≤ ρ) := by
  obtain ⟨ρ, hρ⟩ := band_exists (c := c) (d := d) (m := m) hγ hη.1 hq hω
  refine ⟨ρ, hρ, recovery hγ hη.1 hc hq hω hC hβ hρ, ?_⟩
  intro R L prim
  obtain ⟨bounds, ans⟩ := decode γ hγ hc R L C β hC hβ prim
  exact ⟨bounds, ans ρ, pair_output ω (ans ρ), fun hz => zero_target hz (ans ρ)⟩

open U12W.Square

/-- A sample concentrated at zero over 3ℤ[i] satisfies the small ratio
and all three probability hypotheses with τ = B = 1 and p = 0. -/
theorem square_sample :
    let N := (((0+1) * Nat.totient 4 : ℕ) : ℝ)
    let μ := Measure.dirac ()
    let V₀ := nu 4 * lamq 1 3 0 1 (0+1)
    ∃ α σ : ℝ, 0 < σ ∧ σ = α * 3 ∧
      α ≤ nu 4 * (3 : ℝ) ^ (-(0 : ℝ) / 1) /
        ((2 : ℝ) ^ (1 : ℝ) * 4 * 1 * Real.sqrt N) ∧
      0 ≤ N * σ ^ 2 ∧
      (1 : ℝ) ≤ 3 * Real.exp (2 * (wq 4 3 : ℝ)) * Real.log (2 * 3) ∧
      RingTransferProp127 μ {i : Unit | exampleRun.ndmin ≤ Real.exp (-1 / 5) * V₀}
        1 (Nat.totient 4) 1 1 ∧
      OneSidedTail μ (fun _ => 0) 0 (1 / Real.sqrt 2 * N * σ ^ 2)
        (1 ^ 2 * σ ^ 2) ((0+1) * Nat.totient 4) ∧
      CoefficientBound μ (∅ : Set Unit) 0 ∧
      ‖(0 : ℂ)‖ ≤ 1 * Real.sqrt 0 := by
  intro N μ V₀
  have hn : 0 < N := by
    change (0 : ℝ) < (((0+1) * Nat.totient 4 : ℕ) : ℝ)
    positivity
  let α := nu 4 * (3 : ℝ) ^ (-(0 : ℝ) / 1) /
    ((2 : ℝ) ^ (1 : ℝ) * 4 * 1 * Real.sqrt N)
  have ha : 0 < α := by
    have := nu_pos 4
    unfold α
    positivity
  refine ⟨α, α * 3, by positivity, rfl, le_rfl, by positivity, ?_, ?_, ?_, ?_, by simp⟩
  · have hl : 1 ≤ Real.log (2 * 3) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have he : 1 ≤ Real.exp (2 * (wq 4 3 : ℝ)) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le (by linarith) hl
  · have hv : V₀ = 3 := by norm_num [V₀, nu_four, lamq]
    have hlt : Real.exp (-1 / 5) * V₀ < exampleRun.ndmin := by
      rw [hv]
      change Real.exp (-1 / 5) * 3 < 3
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) / 5 < 0)]
    simp only [RingTransferProp127, hlt.not_ge, Set.setOf_false, measure_empty]
    exact bot_le
  · have ht : 0 < 1 / Real.sqrt 2 * N * (α * 3) ^ 2 := by positivity
    simp only [OneSidedTail, sub_zero, ht.not_ge, Set.setOf_false, measure_empty]
    exact bot_le
  · simp [CoefficientBound]

/-- At conductor four the lattice 3ℤ[i] has rank one, q = 3 and zero target.
All primitive bounds hold with β = 64. The short list is the singleton zero. -/
theorem theorem10a_nonvacuous :
    (1 < (4 : ℚ)) ∧ (0 < (1 : ℚ) ∧ (1 : ℚ) ≤ 1) ∧ 3 ≤ (4 : ℕ) ∧
    2 ≤ (3 : ℕ) ∧ (1 : ℝ) ≤ 1 ∧ 1 ≤ (1 : ℕ) ∧ 1 ≤ (64 : ℕ) ∧
    Primitives exampleRun ledger 4 1 64 ∧ exampleRun.target = 0 ∧
    ∃ ρ, Band 4 1 4 3 0 1 1 ρ ∧ Bounds exampleRun ledger 4 1 64 (exponent 1 le_rfl) ∧
      Answer exampleRun 4 ρ ∧ Recovered exampleRun 4 ρ 0 ∧ solutions exampleRun ρ = {0} := by
  have hp : Primitives exampleRun ledger 4 1 64 := by
    obtain ⟨a,b,c₁,d,e,f,g,h,i,j,k,l,_⟩ := theorem20_nonvacuous
    exact ⟨a,b,c₁,d,e,f,g,h,i,j,k,l⟩
  have hβ : 1 ≤ (64 : ℕ) := by decide +kernel
  obtain ⟨ρ, hρ, _, run⟩ := theorem10a (E := ℂ) (H := V) (c := 4) 4 1 (by norm_num)
    ⟨one_pos, le_rfl⟩ (by decide) 3 0 1 (by decide) 1 le_rfl 1 64 le_rfl hβ
  obtain ⟨bounds, ans, _, _⟩ := run exampleRun ledger hp
  refine ⟨by norm_num, ⟨one_pos, le_rfl⟩, by decide, by decide, le_rfl, le_rfl,
    hβ, hp, rfl, ρ, hρ, bounds, ans, ?_⟩
  have hg : ((4 : ℚ) : ℝ) * ρ < exampleRun.ndmin := by
    refine hρ.2.2.2.trans_lt ?_
    rw [show exampleRun.ndmin = 3 from rfl]
    norm_num [nu_four, lamq] <;>
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) / 4 < 0)]
  have hx : exampleRun.target - (0 : ℂ) ∈ LinearMap.range exampleRun.emb := by
    rw [sub_zero]
    exact Submodule.zero_mem _
  have recov := recovered_of_small hp.1 ans hρ.1 hx (by rw [norm_zero]; exact hρ.1.le) hg
  exact ⟨recov, recov.2.2.2 (by norm_num)⟩

/-- At the same lattice and costs, η = -1 reverses the endpoints. -/
theorem theorem10a_without_positive_eta :
    Primitives exampleRun ledger 4 1 64 ∧ (-1 : ℚ) ≤ 1 ∧
    ¬ ∃ ρ, Band 4 (-1) 4 3 0 1 1 ρ := by
  obtain ⟨_, _, _, _, _, _, _, hp, _⟩ := theorem10a_nonvacuous
  refine ⟨hp, by norm_num, ?_⟩
  rintro ⟨ρ, _, _, lo, hi⟩
  have hv := mul_pos (nu_pos 4)
    (lamq_pos 1 (↑(3 : ℕ)) 0 1 (0+1) one_pos (by norm_num))
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
    (show -(((-1 : ℚ) : ℝ)) / 4 < -(((-1 : ℚ) : ℝ)) / 3 by norm_num)) hv)) (lo.trans hi)

end U12M
