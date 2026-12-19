import Mathlib
import U12A10_Final
import U12A9_NonVac
import U12A6_NonVac

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Non-vacuity and failing cases for the explicit one-query decoder

Concrete instances showing that the hypotheses of `decoder_clauses_of_decode1`,
`theorem10a_explicit`, `theorem10c_explicit`, and `theorem18_explicit` are satisfiable, together
with a concrete failing case showing that dropping the canonical-filtration hypothesis
`IsCanonFilt CF` causes `explicitDec` to violate `U12A8.DecoderClauses`.
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers MeasureTheory

namespace U12A10

/-- Trivial one-step chain `0 < ⊤` on a Euclidean lattice. -/
def trivChain (L : EucLat) : Chain L where
  s := 1
  X := fun i => if i = 0 then ⊥ else ⊤

/-- Non-canonical filtration oracle returning the trivial one-step chain `0 < ⊤` on every lattice. -/
def badOracle : FiltOracle := trivChain

/-- Concrete non-vacuity of `explicitDec` and `decoder_clauses_of_decode1` at `c = 3`, `q = 5`,
`d = m = 1`, `ω2 = 1`: at `(A, u, ρ) = (0, 0, 0)`, `explicitDec` returns `[0]` for any oracle,
and given `CanonSpec`, `Cor112`, and `Lemma105`, a canonical filtration oracle `CF` exists for
which `explicitDec CF` satisfies `U12A8.DecoderClauses`. -/
theorem explicitDec_c3_q5_nonvac :
    Nat.Prime 5 ∧ 3 ≤ 3 ∧
    (∀ CF : FiltOracle,
      explicitDec CF 3 U12A6.K3 5 1 1 1 one_pos 0 0 0 = U12A8.DecOut.list [0]) ∧
    (CanonSpec → Cor112 → Lemma105 →
      ∃ CF : FiltOracle, IsCanonFilt CF ∧
        U12A8.DecoderClauses U12A6.K3 5
          (U12A9.concreteLatIface 3 U12A6.K3 5 1 1 1 one_pos)
          (CycC.nu 3) (Real.sqrt ((1 : ℚ) : ℝ))
          (explicitDec CF 3 U12A6.K3 5 1 1 1 one_pos)) := by
  refine ⟨by norm_num, le_rfl, ?_, ?_⟩
  · intro CF
    have hmem : ((0 : Fin 1 → 𝓞 U12A6.K3), (0 : Fin 1 → 𝓞 U12A6.K3)) ∈
        U12A8.LamSet U12A6.K3 5 (0 : Matrix (Fin 1) (Fin 1) (𝓞 U12A6.K3 ⧸ U12L13.qI U12A6.K3 5)) :=
      fun i => by simp
    have hpt0 : ptLamA U12A6.K3 5
        (0 : Matrix (Fin 1) (Fin 1) (𝓞 U12A6.K3 ⧸ U12L13.qI U12A6.K3 5))
        ⟨(0, 0), hmem⟩ = 0 := by
      apply Subtype.ext
      funext i
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
      · exact Fin.append_left (0 : Fin 1 → 𝓞 U12A6.K3) (0 : Fin 1 → 𝓞 U12A6.K3) i'
      · exact Fin.append_right (0 : Fin 1 → 𝓞 U12A6.K3) (0 : Fin 1 → 𝓞 U12A6.K3) j'
    rw [explicitDec_zero_mem 3 U12A6.K3 CF 5 1 1 1 one_pos 0 0 hmem]
    exact congrArg
      (fun x : ↥(U12A2.LamA 5 (0 : Matrix (Fin 1) (Fin 1) (𝓞 U12A6.K3 ⧸ U12L13.qI U12A6.K3 5))) =>
        U12A8.DecOut.list (L := (U12A9.concreteLatIface 3 U12A6.K3 5 1 1 1 one_pos).LatA 0) [x])
      hpt0
  · intro hcan h112 h105
    let CF : FiltOracle := fun L => (hcan L).1.choose
    have hCF : IsCanonFilt CF := fun L => (hcan L).1.choose_spec
    obtain ⟨h112a, h112b, h112c, h112p⟩ := cor112_A6_of_A1 h112
    exact ⟨CF, hCF, decoder_clauses_of_decode1 CF hCF 3 U12A6.K3 5 1 one_pos
      h112a h112b h112c h112p (l105Img_of_A1 h105) U12A6.nu3_le_one⟩

/-- Concrete non-vacuity of `theorem10a_explicit`: at `c = 31`, `d = m = 1`, `q = 100000007`
prime, `η = 1`, `B0 = 1`, `p0 = 0`, all numeric hypotheses hold with failure bound strictly below
`1`, and given `CanonSpec`, `Cor112`, and `Lemma105`, a canonical filtration oracle `CF` exists
for which `explicitDec CF` satisfies `U12A8.DecoderClauses` at `(c = 31, q, d = 1, m = 1, ω2 = 1)`. -/
theorem theorem10a_explicit_nonvac :
    ∃ q : ℕ, q.Prime ∧ ∃ _ : NeZero q, ∃ α σe : ℝ,
      2 ≤ (q : ℝ) ∧ 0 < σe ∧ 2 < 3 * (1 : ℝ) ∧ σe = α * q ∧
      α ≤ 1 * (q : ℝ) ^ (-((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (1 : ℝ) * 3 * 1 *
          Real.sqrt (((2 * U12A8.nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ))) ∧
      U12A8.LargeModulus 31 (CyclotomicField 31 ℚ) q (d := 1) (m := 1) 1 ∧
      0 ≤ 3 * Real.exp (2 * ((0 : ℕ) : ℝ)) * Real.log (2 * q) ∧
      ENNReal.ofReal (7 * Real.exp (2 * ((0 : ℕ) : ℝ)) * (3 / 2) ^ 2 * Real.log (2 * q) *
          Real.exp (-1 / 5 * (U12A8.nn 31 (CyclotomicField 31 ℚ) : ℝ)))
        + ENNReal.ofReal (Real.exp (-(1 ^ 2 *
          (((2 * U12A8.nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ)) / 1 ^ 4)))
        + ENNReal.ofReal 0 < 1 ∧
      (CanonSpec → Cor112 → Lemma105 →
        ∃ CF : FiltOracle, IsCanonFilt CF ∧
          U12A8.DecoderClauses (CyclotomicField 31 ℚ) q
            (U12A9.concreteLatIface 31 (CyclotomicField 31 ℚ) q 1 1 1 one_pos)
            (CycC.nu 31) (Real.sqrt ((1 : ℚ) : ℝ))
            (explicitDec CF 31 (CyclotomicField 31 ℚ) q 1 1 1 one_pos)) := by
  obtain ⟨q, hqp, hqnz, α, σe, h1, h2, h3, h4, h5, h6, h7, h8⟩ := U12A9.theorem10a_final_nonvac
  refine ⟨q, hqp, hqnz, α, σe, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro hcan h112 h105
  let CF : FiltOracle := fun L => (hcan L).1.choose
  have hCF : IsCanonFilt CF := fun L => (hcan L).1.choose_spec
  obtain ⟨h112a, h112b, h112c, h112p⟩ := cor112_A6_of_A1 h112
  exact ⟨CF, hCF, decoder_clauses_of_decode1 CF hCF 31 (CyclotomicField 31 ℚ) q 1 one_pos
    h112a h112b h112c h112p (l105Img_of_A1 h105)
    (U12A9.nu_le_one_of_canon 31 (by norm_num) hcan)⟩

/-- Concrete non-vacuity of `theorem10c_explicit` at `c = 3`, `q = 5`, `d = m = 1`, `ω2 = 1` with
signed unit coefficients (`U12A8.rad`), together with `U12A8.DecoderClauses` for `explicitDec CF`. -/
theorem theorem10c_explicit_nonvac :
    Nat.Prime 5 ∧ 3 ≤ 3 ∧
    IsProbabilityMeasure (U12A8.mu 3 U12A8.K3 5 1 1 (fun _ _ => U12A8.rad) (fun _ _ => U12A8.rad)) ∧
    (U12A8.rad {x : ℤ | 1 * 1 < |((x : ℤ) : ℝ)|} = 0) ∧
    (1 : ℝ) * 1 ≤ (1 / Real.sqrt ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ)) *
      Real.sqrt (((5 : ℕ) : ℝ) / ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ)) ∧
    (∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂U12A8.rad ≤ 1 ^ 2) ∧
    (∫ v : ℤ × ZMod 5, (((v.1 + (fun _ : ZMod 5 => (0 : ℤ)) v.2 : ℤ) : ℝ)) ^ 2
      ∂(U12A8.rad.prod (U12A8.uq 5)) ≤ 1 ^ 2) ∧
    (U12A8.rad {x : ℤ | ∃ y : ZMod 5, 1 * 1 < |(((x + (fun _ : ZMod 5 => (0 : ℤ)) y : ℤ)) : ℝ)|} = 0) ∧
    U12A8.NormBound1P 3 U12A8.K3 (Real.sqrt ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ)) ∧
    (1 : ℝ) * 1 ≤ 1 ∧
    (CanonSpec → Cor112 → Lemma105 →
      ∃ CF : FiltOracle, IsCanonFilt CF ∧
        U12A8.DecoderClauses U12A8.K3 5
          (U12A9.concreteLatIface 3 U12A8.K3 5 1 1 1 one_pos)
          (CycC.nu 3) (Real.sqrt ((1 : ℚ) : ℝ))
          (explicitDec CF 3 U12A8.K3 5 1 1 1 one_pos)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := U12A9.theorem10c_final_nonvac
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  exact explicitDec_c3_q5_nonvac.2.2.2

/-- Concrete non-vacuity of `theorem18_explicit` at `p = 5`: `5` is prime, `5 ≥ 5`, `4 ∤ 5`,
`ConstantsP 5` holds, `U12Y5.inst5` has rank `4`, and given the five named statements of
`U12A1_Hyp` an oracle satisfying `Spec (fun _ _ => 1)` exists and satisfies `theorem18_explicit`. -/
theorem theorem18_explicit_nonvac :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ ¬ 4 ∣ 5 ∧ U12Y5.ConstantsP 5 ∧
    (U12Y5.inst5.r = 4) ∧
    (PoissonFacts → ReverseMinkowski → Cor112 → Lemma105 → CanonSpec →
      ∃ O : U12Y5.FiltOracle 5, O.Spec (fun _ _ => 1) ∧
        U12Y5.Thm1011 5 (thm1011Args_explicit_p 5 le_rfl) O (fun _ _ => 1) ∧
        ¬ 4 ∣ 5 ∧ U12Y5.ConstantsP 5) := by
  refine ⟨by norm_num, le_rfl, (U12Y5.p_not_dvd4 5 le_rfl).1, U12Y5.constants_p 5 le_rfl, rfl, ?_⟩
  intro hP hRM h112 h105 hcan
  obtain ⟨O, hO⟩ := U12Y5.spec_satisfiable (fun L => (hcan L).1) 5
  exact ⟨O, hO, theorem18_explicit 5 le_rfl O (fun _ _ => 1) hO hP hRM h112 h105 hcan⟩

/-- Failing case when the canonical-filtration hypothesis is dropped on the chain `Z2d`: the
trivial chain `0 < ℤ²` on `Z2d` is not canonical and produces a strictly different `Xle` at
`λ = 3 / 2` than the canonical chain `C0`. -/
theorem failing_noncanon_chain :
    ¬ IsCanonChain Z2d (trivChain Z2d) ∧
    Xle Z2d (trivChain Z2d) (3 / 2) ≠ Xle Z2d C0 (3 / 2) :=
  U12A9.failing_noncanon_chain

/-- Failing case when `IsCanonFilt CF` is dropped for `explicitDec`: the trivial oracle
`badOracle` is not canonical, returns the empty list `[]` at `c = 3`, `q = 5`, `d = m = 1`,
`ω2 = 1`, `A = 0`, `u = 0`, `ρ = 1 / 10` even though `(0, 0) ∈ Λ_A` has distance `0 ≤ 1 / 10`,
and therefore violates `U12A8.DecoderClauses`. -/
theorem failing_noncanon_decode1 :
    ¬ IsCanonFilt badOracle ∧
    explicitDec badOracle 3 U12A6.K3 5 1 1 1 one_pos 0 0 (1 / 10) = U12A8.DecOut.list [] ∧
    ¬ U12A8.DecoderClauses U12A6.K3 5
        (U12A9.concreteLatIface 3 U12A6.K3 5 1 1 1 one_pos)
        (CycC.nu 3) (Real.sqrt ((1 : ℚ) : ℝ))
        (explicitDec badOracle 3 U12A6.K3 5 1 1 1 one_pos) := by
  have hnot_cf : ¬ IsCanonFilt badOracle := fun hCF => U12A1.chain_not_canonical (hCF Z2d)
  let A0 : Matrix (Fin 1) (Fin 1) (𝓞 U12A6.K3 ⧸ U12L13.qI U12A6.K3 5) := 0
  let u0 : Fin 1 → 𝓞 U12A6.K3 := 0
  let M0 : Submodule (𝓞 U12A6.K3) (Fin (1 + 1) → 𝓞 U12A6.K3) := U12A2.LamA 5 A0
  let wt0 : Fin (1 + 1) → ℚ := U12A2.omegaWt 1 1 1
  have hwt0 : ∀ i, 0 < wt0 i := U12A2.omegaWt_pos 1 1 one_pos
  let r0 : ℚ := 1 / 100
  have hr0 : (0 : ℚ) < r0 := by norm_num
  let L0 : EucLat := U12A6.subLat 3 U12A6.K3 (1 + 1) M0 wt0 hwt0
  let X0 : EucLat := U12A6.embLat 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0
  let P0 : EucLat := U12A6.ringLat 3 U12A6.K3 r0 hr0
  let P0ToX0 : P0.Λ →ₗ[ℤ] X0.Λ :=
    (U12A6.embEquiv U12A6.K3 (1 + 1) M0 0).toLinearMap.comp (LinearMap.inr ℤ ↥M0 (𝓞 U12A6.K3))
  let X0Right : Submodule ℤ X0.Λ := LinearMap.range P0ToX0
  let X0Left : Submodule ℤ X0.Λ :=
    LinearMap.range (U12A6.embIncl 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0)
  have hmemR : ∀ v : X0.Λ, v ∈ X0Right ↔ v.1.1 = 0 := by
    intro v
    constructor
    · rintro ⟨a, rfl⟩
      change (U12A6.embEquiv U12A6.K3 (1 + 1) M0 0 (0, a)).1.1 = 0
      rw [U12A6.embEquiv_apply]
      ext i
      simp
    · intro hv
      refine ⟨U12A6.zProj 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 v, ?_⟩
      apply Subtype.ext
      change (U12A6.embEquiv U12A6.K3 (1 + 1) M0 0
        (0, U12A6.zProj 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 v)).1 = v.1
      rw [U12A6.embEquiv_apply]
      apply Prod.ext
      · ext i
        change (((0 : ↥M0).1 i : 𝓞 U12A6.K3) : U12A6.K3) +
            ((U12A6.zProj 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 v : 𝓞 U12A6.K3) : U12A6.K3) * 0 =
          v.1.1 i
        have h0 : (((0 : ↥M0).1 i : 𝓞 U12A6.K3) : U12A6.K3) = 0 :=
          map_zero (algebraMap (𝓞 U12A6.K3) U12A6.K3)
        rw [h0, mul_zero, add_zero]
        exact (congr_fun hv i).symm
      · exact U12A6.zProj_coe 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 v
  have hmemL : ∀ v : X0.Λ, v ∈ X0Left ↔ v.1.2 = 0 := by
    intro v
    change v ∈ LinearMap.range (U12A6.embIncl 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0) ↔ v.1.2 = 0
    rw [U12A6.range_embIncl, LinearMap.mem_ker]
    constructor
    · intro h
      rw [← U12A6.zProj_coe 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 v, h]
      rfl
    · intro h
      have hz : ((U12A6.zProj 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 v : 𝓞 U12A6.K3) : U12A6.K3) =
          ((0 : 𝓞 U12A6.K3) : U12A6.K3) := by
        rw [U12A6.zProj_coe, h]; rfl
      exact Subtype.ext hz
  have hdisj : X0Left ⊓ X0Right = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hL, hR⟩
    rw [hmemL] at hL
    rw [hmemR] at hR
    apply Subtype.ext
    exact Prod.ext hR hL
  have horth : ∀ a ∈ X0Left, ∀ b ∈ X0Right, X0.B a b = 0 := by
    intro a ha b hb
    rw [hmemL] at ha
    rw [hmemR] at hb
    change (∑ i : Fin (1 + 1), wt0 i * U12L19.form 3 U12A6.K3 (a.1.1 i) (b.1.1 i)) +
        r0 * U12L19.form 3 U12A6.K3 a.1.2 b.1.2 = 0
    rw [ha, hb]
    simp [U12L19.form]
  have hsup : X0Left ⊔ X0Right = ⊤ := by
    rw [_root_.eq_top_iff]
    intro v _
    let v' : ↥(U12A6.embSub U12A6.K3 (1 + 1) M0 0) := v
    set p := (U12A6.embEquiv U12A6.K3 (1 + 1) M0 0).symm v'
    have hv' : v' = U12A6.embEquiv U12A6.K3 (1 + 1) M0 0 (p.1, 0) +
        U12A6.embEquiv U12A6.K3 (1 + 1) M0 0 (0, p.2) := by
      rw [← map_add]
      have : (p.1, (0 : 𝓞 U12A6.K3)) + ((0 : ↥M0), p.2) = p := Prod.ext (add_zero _) (zero_add _)
      rw [this, LinearEquiv.apply_symm_apply]
    have hv : v = U12A6.embIncl 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 p.1 + P0ToX0 p.2 := hv'
    rw [hv]
    exact Submodule.add_mem_sup ⟨p.1, rfl⟩ ⟨p.2, rfl⟩
  have hP0_isom : ∀ a b : P0.Λ, X0.B (P0ToX0 a) (P0ToX0 b) = P0.B a b := by
    intro a b
    let a' : 𝓞 U12A6.K3 := a
    let b' : 𝓞 U12A6.K3 := b
    change (∑ i : Fin (1 + 1), wt0 i *
          U12L19.form 3 U12A6.K3 ((U12A6.embEquiv U12A6.K3 (1 + 1) M0 0 (0, a')).1.1 i)
            ((U12A6.embEquiv U12A6.K3 (1 + 1) M0 0 (0, b')).1.1 i)) +
        r0 * U12L19.form 3 U12A6.K3 (U12A6.embEquiv U12A6.K3 (1 + 1) M0 0 (0, a')).1.2
          (U12A6.embEquiv U12A6.K3 (1 + 1) M0 0 (0, b')).1.2 =
      r0 * U12L19.form 3 U12A6.K3 (a' : U12A6.K3) (b' : U12A6.K3)
    rw [U12A6.embEquiv_apply, U12A6.embEquiv_apply]
    have h0 : ∀ i : Fin (1 + 1), (((0 : ↥M0).1 i : 𝓞 U12A6.K3) : U12A6.K3) = 0 :=
      fun _ => map_zero (algebraMap (𝓞 U12A6.K3) U12A6.K3)
    simp only [h0, mul_zero, add_zero]
    have hf0 : U12L19.form 3 U12A6.K3 0 0 = 0 := by simp [U12L19.form]
    simp [hf0]
  have hdet_right : detSq X0 X0Right = 3 / 40000 := by
    have h := U12A6.detSq_map_isom P0ToX0 hP0_isom ⊤
    rw [Submodule.map_top] at h
    change detSq X0 X0Right = detSq P0 ⊤ at h
    rw [h, U12A6.detSq_ringLat_top 3 U12A6.K3 r0 hr0, U12A6.totient_three,
      show 2 * 2 = 4 by norm_num, U12A6.nu3_pow_four]
    dsimp only [r0]
    push_cast
    norm_num
  have hrk_right : rkL X0 X0Right = 2 := by
    have h := U12A6.rkL_map_isom P0ToX0 hP0_isom ⊤
    rw [Submodule.map_top] at h
    change rkL X0 X0Right = rkL P0 ⊤ at h
    rw [h, U12A6.rkL_ringLat_top 3 U12A6.K3 r0 hr0, U12A6.totient_three]
  have hdet_left : detSq X0 X0Left = detSq L0 ⊤ := by
    have h := U12A6.detSq_map_isom (U12A6.embIncl 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0)
      (U12A6.embIncl_isom 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0) ⊤
    rw [Submodule.map_top] at h
    exact h
  have hrkL0 : rkL L0 ⊤ = 4 := by
    rw [rkL_top]
    change Module.finrank ℤ ↥M0 = 4
    have hfin : M0.toAddSubgroup.index ≠ 0 := by
      rw [U12A2.index_LamA 3 U12A6.K3 5 A0]
      exact pow_ne_zero _ (NeZero.ne 5)
    rw [U12A2.finrank_of_index_ne_zero 3 U12A6.K3 M0 hfin, U12A6.totient_three]
  have hrk_left : rkL X0 X0Left = 4 := by
    have h := U12A6.rkL_map_isom (U12A6.embIncl 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0)
      (U12A6.embIncl_isom 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0) ⊤
    rw [Submodule.map_top] at h
    exact h.trans hrkL0
  have hsplit := U12A6.detSq_sup_of_orth X0 X0Left X0Right hdisj horth
  rw [hsup] at hsplit
  have hrkX0 : rkL X0 ⊤ = 6 := by rw [hsplit.2, hrk_left, hrk_right]
  have hdetL0_eq : detSq L0 ⊤ = (nd L0 ⊤) ^ 8 := by
    have h1 := U12A9.nd_top_pow_rkL L0
    rw [hrkL0] at h1
    have hsq : (Real.sqrt (detSq L0 ⊤)) ^ 2 = ((nd L0 ⊤) ^ 4) ^ 2 := congrArg (· ^ 2) h1.symm
    rw [Real.sq_sqrt (detSq_pos L0 ⊤).le, ← pow_mul] at hsq
    exact hsq
  have hndL0_eq : nd L0 ⊤ =
      CycC.nu 3 * U12XT10.lamq (Real.sqrt ((1 : ℚ) : ℝ)) 5 1 1 (1 + 1) :=
    (nd_subLat_A6_eq_A2 3 U12A6.K3 M0 wt0 hwt0 ⊤).trans
      (U12A9.nd_LamA_eq 3 U12A6.K3 5 (d := 1) (m := 1) (Nat.succ_pos 1) (Nat.succ_pos 4) A0 1 one_pos)
  have hlamq_ge : (1 : ℝ) ≤ U12XT10.lamq (Real.sqrt ((1 : ℚ) : ℝ)) 5 1 1 (1 + 1) := by
    unfold U12XT10.lamq
    simp only [Rat.cast_one, Real.sqrt_one, Real.one_rpow, one_mul]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hndL0_ge : CycC.nu 3 ≤ nd L0 ⊤ := by
    rw [hndL0_eq]
    nlinarith [U12A6.nu3_pos]
  have hdetL0_ge : (9 / 16 : ℝ) ≤ detSq L0 ⊤ := by
    rw [hdetL0_eq]
    have hpow : (CycC.nu 3) ^ 8 ≤ (nd L0 ⊤) ^ 8 :=
      pow_le_pow_left₀ U12A6.nu3_pos.le hndL0_ge 8
    have hnu8 : (CycC.nu 3) ^ 8 = 9 / 16 := by
      have : (CycC.nu 3) ^ 8 = ((CycC.nu 3) ^ 4) ^ 2 := by ring
      rw [this, U12A6.nu3_pow_four]
      norm_num
    linarith
  have hdetX0_ge : (27 / 640000 : ℝ) ≤ detSq X0 ⊤ := by
    rw [hsplit.1, hdet_left, hdet_right]
    nlinarith [hdetL0_ge]
  have hndX0_pow12 : (nd X0 ⊤) ^ 12 = detSq X0 ⊤ := by
    have h1 := U12A9.nd_top_pow_rkL X0
    rw [hrkX0] at h1
    have hsq : ((nd X0 ⊤) ^ 6) ^ 2 = (Real.sqrt (detSq X0 ⊤)) ^ 2 := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (detSq_pos X0 ⊤).le, ← pow_mul] at hsq
    exact hsq
  have hlam12 : (Real.sqrt 2 * (1 / 10 : ℝ)) ^ 12 = 64 / 10 ^ 12 := by
    have h1 : (Real.sqrt 2 * (1 / 10 : ℝ)) ^ 12 =
        ((Real.sqrt 2) ^ 2) ^ 6 * (1 / 10 : ℝ) ^ 12 := by ring
    rw [h1, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt_pow : (Real.sqrt 2 * (1 / 10 : ℝ)) ^ 12 < (nd X0 ⊤) ^ 12 := by
    rw [hlam12, hndX0_pow12]
    linarith [hdetX0_ge]
  have hlt_nd : Real.sqrt 2 * (1 / 10 : ℝ) < nd X0 ⊤ :=
    lt_of_pow_lt_pow_left₀ 12 (nd_pos X0 ⊤).le hlt_pow
  have hXle_bot : Xle X0 (badOracle X0) (Real.sqrt 2 * (1 / 10 : ℝ)) = ⊥ := by
    have hle1 : XleIdx X0 (badOracle X0) (Real.sqrt 2 * (1 / 10 : ℝ)) ≤ 1 :=
      XleIdx_le X0 (badOracle X0) _
    have hidx0 : XleIdx X0 (badOracle X0) (Real.sqrt 2 * (1 / 10 : ℝ)) = 0 := by
      rcases XleIdx_spec X0 (badOracle X0) (Real.sqrt 2 * (1 / 10 : ℝ)) with h0 | hle
      · exact h0
      · have hcases : XleIdx X0 (badOracle X0) (Real.sqrt 2 * (1 / 10 : ℝ)) = 0 ∨
            XleIdx X0 (badOracle X0) (Real.sqrt 2 * (1 / 10 : ℝ)) = 1 := by omega
        rcases hcases with h0 | h1
        · exact h0
        · rw [h1] at hle
          have hle' : ndQ X0 ⊥ ⊤ ≤ Real.sqrt 2 * (1 / 10 : ℝ) := hle
          rw [ndQ_bot] at hle'
          linarith
    unfold Xle
    rw [hidx0]
    rfl
  have hdec1_empty :
      U12A6.decode1 badOracle 3 U12A6.K3 M0 wt0 hwt0 0 (1 / 10) r0 hr0 = U12A6.DecOut.list ∅ := by
    unfold U12A6.decode1
    dsimp only
    have hno1 : ¬ ∃ v ∈ Xle X0 (badOracle X0) (Real.sqrt 2 * (1 / 10 : ℝ)),
        U12A6.zProj 3 U12A6.K3 (1 + 1) M0 wt0 hwt0 0 r0 hr0 v = 1 := by
      rintro ⟨v, hv, hv1⟩
      rw [hXle_bot, Submodule.mem_bot] at hv
      rw [hv, map_zero] at hv1
      exact zero_ne_one hv1
    exact dif_neg hno1
  have ht0 : targetVec (d := 1) U12A6.K3 u0 = 0 := by
    funext i
    unfold targetVec
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
    · exact Fin.append_left _ _ i'
    · rw [Fin.append_right]
      simp [u0]
  obtain ⟨hr0', hexp⟩ := explicitDec_pos 3 U12A6.K3 badOracle 5 1 1 1 one_pos A0 u0
    (by norm_num : (0 : ℝ) < 1 / 10)
    (by dsimp only [r0]; push_cast; norm_num : (1 / 10 : ℝ) ^ 2 = (r0 : ℝ))
  have hdec1_eq :
      U12A6.decode1 badOracle 3 U12A6.K3 (U12A2.LamA 5 A0) (U12A2.omegaWt 1 1 1)
        (U12A2.omegaWt_pos 1 1 one_pos) (targetVec (d := 1) U12A6.K3 u0) (1 / 10) r0 hr0' =
      U12A6.DecOut.list ∅ := by
    rw [ht0]
    exact hdec1_empty
  have hexp_nil :
      explicitDec badOracle 3 U12A6.K3 5 1 1 1 one_pos A0 u0 (1 / 10) = U12A8.DecOut.list [] :=
    hexp.trans <|
      (congrArg (toA8DecOut (L := (U12A9.concreteLatIface 3 U12A6.K3 5 1 1 1 one_pos).LatA A0))
        hdec1_eq).trans
        (congrArg (U12A8.DecOut.list (L := (U12A9.concreteLatIface 3 U12A6.K3 5 1 1 1 one_pos).LatA A0))
          (Finset.toList_empty : (∅ : Finset ↥M0).toList = []))
  refine ⟨hnot_cf, hexp_nil, ?_⟩
  intro hclauses
  have h1 := (hclauses A0 u0 (1 / 10) r0 (by dsimp only [r0]; push_cast; norm_num)).1 [] hexp_nil
  let p0 : U12A8.LamSet U12A6.K3 5 A0 := ⟨(0, 0), fun i => by simp [A0]⟩
  have hdist :
      Real.sqrt (U12A8.NrmW U12A6.K3 (Real.sqrt ((1 : ℚ) : ℝ)) p0.1.1 (u0 - p0.1.2)) ≤ 1 / 10 := by
    have hN0 : U12A8.Nrm U12A6.K3 0 = 0 := by
      unfold U12A8.Nrm; simp
    have hNW : U12A8.NrmW U12A6.K3 (Real.sqrt ((1 : ℚ) : ℝ)) p0.1.1 (u0 - p0.1.2) = 0 := by
      unfold U12A8.NrmW
      simp [p0, u0, hN0]
    rw [hNW, Real.sqrt_zero]
    norm_num
  simpa using h1 p0 hdist

end U12A10
