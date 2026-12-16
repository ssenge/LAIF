import Mathlib
import MultiFactorTheorem1
import MultiFactorShortBasis
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- [1, Thm 3.18] (via [1, Prop. 3.14]) with the elements `x_1, ..., x_r` allowed to depend on the
tuple `b`, as in [1, Thm 3.18]: if the second moment bound holds for the uniform distribution on a
finite set `S` of tuples of units, then with probability `1 - O(d^{-d})` the lattice `L` has a
basis of vectors of norm at most `e^{42 (d + r)}`. -/
def ShortBasisFromMomentsDep : Prop :=
  ∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (d r : ℕ) (x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ)
      (S : Finset (Fin d → ℕ)),
    2 ≤ d → r ≤ d → (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) → S.Nonempty →
    (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N)) →
    (∀ H : ℕ, Real.exp (10 * (d : ℝ)) ≤ H →
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
          Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)),
        Real.sqrt (avgR S (fun b => ‖Fchar χ H d b‖ ^ 2)) ≤
          (d : ℝ) ^ (-(2 * (d : ℝ))) * (H : ℝ) ^ d) →
    (1 - K * (d : ℝ) ^ (-(d : ℝ))) * (S.card : ℝ) ≤
      ((S.filter (fun b => HasShortBasis (d + r) (InRel N d r b (x b))
        (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ)

/-- The form with `x` depending on `b` implies the form with fixed `x`. -/
theorem shortBasisFromMoments_of_dep (h : ShortBasisFromMomentsDep) : ShortBasisFromMoments := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun N _ d r x S => hK N d r (fun _ => x) S⟩

/-- Derivation of the dependent form from the cited lemmas [1, Lemmas 3.4, 3.7, 3.8, 3.16, 3.17]
(the good set of tuples `b` is defined by the moment sums only, not by `x`). -/
theorem shortBasisDep_of_cited (h34 : Lemma34) (h37 : Lemma37) (h38 : Lemma38)
    (h316 : Lemma316) (h317 : Lemma317) : ShortBasisFromMomentsDep := by
  obtain ⟨C, hC0, hC⟩ := h38
  obtain ⟨n0, hn0⟩ := eventually_poly_le
  set d0 : ℕ := max (max n0 4) ⌈4 * C⌉₊ with hd0def
  refine ⟨max 2 ((d0 : ℝ) ^ d0), ?_⟩
  intro N _ d r x S hd2 hrd hN hSne hunit hmom
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  set q : ℝ := (d : ℝ) ^ (-(d : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hdpos _
  have hq1 : q ≤ 1 := by
    have := inv_rpow_le d hd1
    refine this.trans ?_
    rw [div_le_one hdpos]; exact_mod_cast hd1
  by_cases hdd : d < d0
  · -- small d: the bound is trivial
    have hKd : (1 : ℝ) ≤ max 2 ((d0 : ℝ) ^ d0) * q := by
      have h1 : (d : ℝ) ^ d ≤ (d0 : ℝ) ^ d0 := by
        have : d ^ d ≤ d0 ^ d0 :=
          (Nat.pow_le_pow_left hdd.le d).trans (Nat.pow_le_pow_right (by omega) hdd.le)
        exact_mod_cast this
      have h2 : q = ((d : ℝ) ^ d)⁻¹ := rpow_neg_nat' _ hdpos d
      have hpd : (0 : ℝ) < (d : ℝ) ^ d := by positivity
      calc (1 : ℝ) = (d : ℝ) ^ d * q := by rw [h2]; field_simp
        _ ≤ max 2 ((d0 : ℝ) ^ d0) * q := by
            gcongr; exact h1.trans (le_max_right _ _)
    have : (1 - max 2 ((d0 : ℝ) ^ d0) * q) * (S.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    exact this.trans (Nat.cast_nonneg _)
  · -- large d
    push_neg at hdd
    have hd4 : 4 ≤ d := by
      have : 4 ≤ d0 := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have hdn0 : n0 ≤ d + r := by
      have : n0 ≤ d0 := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hdC : 4 * C ≤ d := by
      have : ⌈4 * C⌉₊ ≤ d0 := le_max_right _ _
      have h2 : ⌈4 * C⌉₊ ≤ d := this.trans hdd
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have hnum := hn0 (d + r) hdn0
    obtain ⟨hM, -⟩ := h34 N d hd1 hN
    have hM1 := Mstar_pos N d
    set M := Mstar N d with hMdef
    -- the exceptional sets
    set H0 := H0f d r with hH0
    set H1 := H1f d r with hH1
    have hH0ge : (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H0 := H0f_ge d r
    have hlt : H0f d r ≤ H1f d r := by
      unfold H1f
      have : 1 ≤ kf d r := by
        have : (1 : ℝ) ≤ kf d r := by
          have h5 : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ (d + r) := one_le_pow₀ (by norm_num)
          have : (1 : ℝ) ≤ (d : ℝ) * ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r) :=
            one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd1) (by exact_mod_cast (by omega : 1 ≤ d + r))) h5
          exact this.trans (kf_ge d r)
        exact_mod_cast this
      nlinarith
    have hH1ge : (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H1 := by
      refine hH0ge.trans ?_; exact_mod_cast hlt
    have hmomH : ∀ H : ℕ, (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H →
        ((S.filter (fun b => q * (2 * (H : ℝ) + 1) ^ d < Zsum N d H b)).card : ℝ) ≤
          (S.card : ℝ) * (d : ℝ) ^ (-(2 * (d : ℝ))) := by
      intro H hH
      have hE : Real.exp (10 * (d : ℝ)) ≤ H := by
        have h1 : Real.exp (10 * (d : ℝ)) ≤ Real.exp (31 * ((d + r : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
        have h2 : Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          nlinarith [Real.exp_pos (31 * ((d + r : ℕ) : ℝ))]
        linarith
      have hH1' : 1 ≤ H := by
        have : (1 : ℝ) ≤ H := (Real.one_le_exp (by positivity)).trans hE
        exact_mod_cast this
      exact bad_count N d H S hd1 hH1' (hmom H hE)
    have hb0 := hmomH H0 hH0ge
    have hb1 := hmomH H1 hH1ge
    set Bad0 := S.filter (fun b => q * (2 * (H0 : ℝ) + 1) ^ d < Zsum N d H0 b) with hBad0
    set Bad1 := S.filter (fun b => q * (2 * (H1 : ℝ) + 1) ^ d < Zsum N d H1 b) with hBad1
    have hsub : S \ (Bad0 ∪ Bad1) ⊆ S.filter (fun b => HasShortBasis (d + r) (InRel N d r b (x b))
        (Real.exp (42 * ((d : ℝ) + r)))) := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_union] at hb
      obtain ⟨hbS, hnot⟩ := hb
      push_neg at hnot
      refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
      have n0' := hnot.1; have n1' := hnot.2
      simp only [hBad0, hBad1, Finset.mem_filter, not_and, not_lt] at n0' n1'
      exact basis_of_good h37 C hC0 hC h316 h317 N d r M b (x b) (hunit b hbS) hd4 hdC hnum hM1 hM
        (n0' hbS) (n1' hbS)
    have hcard : (S.card : ℝ) ≤ ((S \ (Bad0 ∪ Bad1)).card : ℝ) + Bad0.card + Bad1.card := by
      have h1 : S.card ≤ (S \ (Bad0 ∪ Bad1)).card + (Bad0 ∪ Bad1).card := by
        calc S.card ≤ ((S \ (Bad0 ∪ Bad1)) ∪ (Bad0 ∪ Bad1)).card :=
              Finset.card_le_card (fun x hx => by
                by_cases h : x ∈ Bad0 ∪ Bad1
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
          _ ≤ _ := Finset.card_union_le _ _
      have h2 : (Bad0 ∪ Bad1).card ≤ Bad0.card + Bad1.card := Finset.card_union_le _ _
      exact_mod_cast h1.trans (by omega)
    have hgood : ((S \ (Bad0 ∪ Bad1)).card : ℝ) ≤ ((S.filter (fun b => HasShortBasis (d + r)
        (InRel N d r b (x b)) (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hq2 : (d : ℝ) ^ (-(2 * (d : ℝ))) = q ^ 2 := rpow_neg_two_mul d hd1
    have hK : (2 : ℝ) ≤ max 2 ((d0 : ℝ) ^ d0) := le_max_left _ _
    have hq2le : q ^ 2 ≤ q := by nlinarith
    have : (1 - max 2 ((d0 : ℝ) ^ d0) * q) * (S.card : ℝ) ≤ ((S \ (Bad0 ∪ Bad1)).card : ℝ) := by
      rw [hq2] at hb0 hb1
      nlinarith [mul_le_mul_of_nonneg_left hK (mul_nonneg hq0.le hs.le)]
    exact this.trans hgood


/-- Theorem 1, short basis, with `x` depending on the tuple `b` of primes. -/
theorem theorem1_basis_dep (hGRH : GRH_Dirichlet) (hCSB : CharSumBound)
    (hSB : ShortBasisFromMomentsDep) :
    ∃ (d0 : ℕ) (K : ℝ), ∀ d : ℕ, d0 ≤ d → ∀ (N : ℕ) [NeZero N],
      (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) → ∀ r : ℕ, r ≤ d →
      ∀ x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ,
      (1 - K * (d : ℝ) ^ (-(d : ℝ))) *
          ((Fintype.piFinset fun _ : Fin d => primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).card : ℝ) ≤
        (((Fintype.piFinset fun _ : Fin d => primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
          (fun b => HasShortBasis (d + r) (InRel N d r b (x b))
            (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ) := by
  obtain ⟨K, hK⟩ := hSB
  obtain ⟨d0, hd0⟩ := lemma1 hGRH hCSB
  refine ⟨max d0 2, K, fun d hd N _ hN r hr x => ?_⟩
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
  have hdd : d0 ≤ d := le_trans (le_max_left _ _) hd
  apply hK N d r x _ hd2 hr hN
  · exact Fintype.piFinset_nonempty.mpr fun _ => primesUpTo_nonempty d (by omega) N hN
  · intro b hb i
    exact coprime_isUnit ((Fintype.mem_piFinset.mp hb) i)
  · intro H hH
    exact hd0 d hdd N hN H hH

/-- [3], combined with [1, Lemma 4.2], as used in [1, Section 4.2], for the parameters of
Theorem 1 only: for `n ≥ 4` and `d = ⌈√n⌉`, the circuit with `d` multiplications of `m`-bit
numbers for an `n`-bit modulus has `G n d m ≤ c d (n log n + T m d)` gates and
`Q n d m ≤ c (n log n + T m d)` qubits. -/
def CircuitCostBoundSqrt (T : ℕ → ℕ → ℝ) (G Q : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ n d m : ℕ, 4 ≤ n → d = ⌈Real.sqrt n⌉₊ →
    G n d m ≤ c * d * (n * Real.log n + T m d) ∧ Q n d m ≤ c * (n * Real.log n + T m d)

/-- The restricted cost hypothesis is implied by the unrestricted one. -/
theorem circuitCostBoundSqrt_of_all {T : ℕ → ℕ → ℝ} {G Q : ℕ → ℕ → ℕ → ℝ}
    (h : CircuitCostBound T G Q) : CircuitCostBoundSqrt T G Q := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n d m hn hd => h n d m ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hn4
  have hdge : Real.sqrt n ≤ d := by rw [hd]; exact Nat.le_ceil _
  have : (2 : ℝ) ≤ d := le_trans hx hdge
  exact_mod_cast this

/-- Cost of Theorem 1 from the restricted cost hypothesis. -/
theorem cost_theorem_sqrt (T : ℕ → ℕ → ℝ) (G Q : ℕ → ℕ → ℕ → ℝ) (hT : ProductCostBound T)
    (hC : CircuitCostBoundSqrt T G Q) :
    ∃ C : ℝ, ∀ n d m : ℕ, 4 ≤ n → d = ⌈Real.sqrt n⌉₊ → m ≤ 31 * d →
      G n d m ≤ C * (Real.sqrt n * n) * (Real.log n) ^ 2 ∧ Q n d m ≤ C * n * (Real.log n) ^ 2 := by
  obtain ⟨c1, hc1, hT'⟩ := hT
  obtain ⟨c, hc, hC'⟩ := hC
  refine ⟨3 / 2 * c * (1 + 2000 * c1), fun n d m hn hd hm => ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hn4
  have hdlt : (d : ℝ) < Real.sqrt n + 1 := by rw [hd]; exact Nat.ceil_lt_add_one (by positivity)
  have hdge : Real.sqrt n ≤ d := by rw [hd]; exact Nat.le_ceil _
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ d := le_trans hx hdge
    exact_mod_cast this
  have hd15 : (d : ℝ) ≤ 3 / 2 * Real.sqrt n := by linarith
  obtain ⟨hT0, hTle⟩ := hT' m d hd2
  have hca := cost_arithmetic n hn d hd m hm
  have hlogn : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hTn : T m d ≤ 2000 * c1 * (n * (Real.log n) ^ 2) := by
    calc T m d ≤ c1 * (((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d)) := by
          have := hTle; linarith
      _ ≤ c1 * (2000 * n * (Real.log n) ^ 2) := mul_le_mul_of_nonneg_left hca hc1
      _ = 2000 * c1 * (n * (Real.log n) ^ 2) := by ring
  have hnl : (n : ℝ) * Real.log n ≤ n * (Real.log n) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg this (sub_nonneg.mpr hlogn), Real.log_pos (by linarith : (1:ℝ) < n)]
  have hsum : (n : ℝ) * Real.log n + T m d ≤ (1 + 2000 * c1) * (n * (Real.log n) ^ 2) := by
    nlinarith
  have hsum0 : 0 ≤ (n : ℝ) * Real.log n + T m d := by
    have : (0 : ℝ) ≤ n * Real.log n := by positivity
    linarith
  obtain ⟨hG, hQ⟩ := hC' n d m hn hd
  constructor
  · calc G n d m ≤ c * d * (n * Real.log n + T m d) := hG
      _ ≤ c * (3 / 2 * Real.sqrt n) * ((1 + 2000 * c1) * (n * (Real.log n) ^ 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hd15 hc) hsum hsum0 (by positivity)
      _ = 3 / 2 * c * (1 + 2000 * c1) * (Real.sqrt n * n) * (Real.log n) ^ 2 := by ring
  · calc Q n d m ≤ c * (n * Real.log n + T m d) := hQ
      _ ≤ c * ((1 + 2000 * c1) * (n * (Real.log n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hc
      _ ≤ 3 / 2 * c * (1 + 2000 * c1) * n * (Real.log n) ^ 2 := by
          have : 0 ≤ c * ((1 + 2000 * c1) * (n * (Real.log n) ^ 2)) := by positivity
          nlinarith

/-- **Theorem 1** with `x` depending on `b` in clause (1) and the cost hypothesis restricted to
`d = ⌈√n⌉`, `n ≥ 4`. The statements (2) to (4) are unchanged. -/
theorem theorem1_dep (hGRH : GRH_Dirichlet) (hCSB : CharSumBound)
    (hSB : ShortBasisFromMomentsDep)
    (T : ℕ → ℕ → ℝ) (G Q : ℕ → ℕ → ℕ → ℝ) (hT : ProductCostBound T)
    (hC : CircuitCostBoundSqrt T G Q) :
    (∃ (d0 : ℕ) (K : ℝ), ∀ d : ℕ, d0 ≤ d → ∀ (N : ℕ) [NeZero N],
      (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) → ∀ r : ℕ, r ≤ d →
      ∀ x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ,
      (1 - K * (d : ℝ) ^ (-(d : ℝ))) *
          ((Fintype.piFinset fun _ : Fin d => primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).card : ℝ) ≤
        (((Fintype.piFinset fun _ : Fin d => primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
          (fun b => HasShortBasis (d + r) (InRel N d r b (x b))
            (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ)) ∧
    (∀ d : ℕ, 1680 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      (((Fintype.piFinset fun _ : Fin (d ^ 4) => Icc 1 ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
        (fun s => (univ.filter (fun i => s i ∈ primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊)).card < d)).card : ℝ)
        ≤ (1 / (N : ℝ)) * ((⌊Real.exp (21 * (d : ℝ))⌋₊ : ℝ) ^ (d ^ 4))) ∧
    (∀ d : ℕ, 1 ≤ d → Nat.size ⌊Real.exp (21 * (d : ℝ))⌋₊ ≤ 31 * d) ∧
    (∃ C : ℝ, ∀ n d m : ℕ, 4 ≤ n → d = ⌈Real.sqrt n⌉₊ → m ≤ 31 * d →
      G n d m ≤ C * (Real.sqrt n * n) * (Real.log n) ^ 2 ∧ Q n d m ≤ C * n * (Real.log n) ^ 2) :=
  ⟨theorem1_basis_dep hGRH hCSB hSB, fun d hd N _ hN => sampling_step d hd N hN,
    fun d hd => bits_le d hd, cost_theorem_sqrt T G Q hT hC⟩

#print axioms shortBasisDep_of_cited
#print axioms shortBasisFromMoments_of_dep
#print axioms theorem1_basis_dep
#print axioms circuitCostBoundSqrt_of_all
#print axioms cost_theorem_sqrt
#print axioms theorem1_dep

end MultiFactor
