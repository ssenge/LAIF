import Mathlib
import MlweJ
import Targets.LatDefs
/-!
# Unit T11_Out_a: the output predicate of the algorithms on module lattices

Monotonicity of `OutFilt`, existence of an output with one factor for all module lattices of
bounded bit length, impossibility of the factor `0`, and existence of module lattices.
-/
open MlweTargets MlweJ

noncomputable section
namespace MlweTargets

theorem outFilt_mono {n : ℕ} (L : Submodule ℤ (E n)) {ε₁ ε₂ f₁ f₂ : ℝ} (hε : ε₁ ≤ ε₂) (hf : f₁ ≤ f₂)
    (h : OutFilt L ε₂ f₁) : OutFilt L ε₁ f₂ := by
  obtain ⟨v, hv, hmem, hsp⟩ := h
  refine ⟨v, hv, hmem, fun L' hL' hne => (hsp L' hL' hne).trans ?_⟩
  apply Submodule.span_mono
  rintro w ⟨i, rfl, hi⟩
  exact ⟨i, rfl, hi.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hf) (eta_anti L' hε))⟩

theorem outFilt_zero_false {n : ℕ} (L : Submodule ℤ (E n)) (hn : 1 ≤ n) (ε : ℝ) :
    ¬ OutFilt L ε 0 := by
  rintro ⟨v, hv, hmem, hsp⟩
  have hv0 : v ⟨0, hn⟩ ≠ 0 := hv.ne_zero _
  have hle : Submodule.span ℤ {v ⟨0, hn⟩} ≤ L := by
    rw [Submodule.span_le]; simpa using hmem ⟨0, hn⟩
  have hne : Submodule.span ℤ {v ⟨0, hn⟩} ≠ ⊥ := by
    intro h
    apply hv0
    have : v ⟨0, hn⟩ ∈ Submodule.span ℤ {v ⟨0, hn⟩} := Submodule.subset_span rfl
    rw [h] at this
    simpa using this
  have hin : v ⟨0, hn⟩ ∈ (Submodule.span ℤ {v ⟨0, hn⟩} : Set (E n)) := Submodule.subset_span rfl
  have := hsp _ hle hne hin
  have hz : {w : E n | ∃ i, w = v i ∧ ENNReal.ofReal ‖v i‖ ≤ ENNReal.ofReal 0 * eta
      (Submodule.span ℤ {v ⟨0, hn⟩}) ε} ⊆ {0} := by
    rintro w ⟨i, rfl, hi⟩
    simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hi
    simpa using hi
  have h2 := Submodule.span_mono (R := ℝ) hz
  have h3 : v ⟨0, hn⟩ ∈ Submodule.span ℝ ({0} : Set (E n)) := h2 this
  simp at h3
  exact hv0 h3

/-- A sublattice has a larger smoothing parameter. -/
lemma eta_le_of_le {n : ℕ} {L L' : Submodule ℤ (E n)} (h : L' ≤ L) (ε : ℝ) :
    eta L ε ≤ eta L' ε := by
  refine sInf_le_sInf ?_
  rintro t ⟨s, hs, ht, hg⟩
  refine ⟨s, hs, ht, le_trans ?_ hg⟩
  unfold dualG
  have hinj : Function.Injective (fun y : {y : E n // y ∈ dualSet L ∧ y ≠ 0} =>
      (⟨y.1, fun x hx => y.2.1 x (h hx), y.2.2⟩ : {y : E n // y ∈ dualSet L' ∧ y ≠ 0})) := by
    intro a b hab
    exact Subtype.ext (Subtype.mk.inj hab)
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun y : {y : E n // y ∈ dualSet L' ∧ y ≠ 0} =>
      ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2 * ‖y.1‖ ^ 2)))

/-- A basis of the whole space gives an output with a finite factor. -/
lemma outFilt_basis {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) (hn : 1 ≤ n) (ε : ℝ) :
    ∃ r0 : ℝ, 0 < r0 ∧ OutFilt (lat b) ε r0 := by
  obtain ⟨s0, hs0, hle⟩ := eta_pos b hb hn ε
  have hS : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact hb.span_eq_top_of_card_eq_finrank (by simp)
  refine ⟨(∑ i, ‖b i‖ + 1) / s0, by positivity, b, hb,
    fun i => Submodule.subset_span ⟨i, rfl⟩, fun L' hL' _ => ?_⟩
  have hall : ∀ i, ENNReal.ofReal ‖b i‖ ≤
      ENNReal.ofReal ((∑ i, ‖b i‖ + 1) / s0) * eta L' ε := by
    intro i
    calc ENNReal.ofReal ‖b i‖ ≤ ENNReal.ofReal ((∑ i, ‖b i‖ + 1) / s0) * ENNReal.ofReal s0 := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hs0.ne']
          apply ENNReal.ofReal_le_ofReal
          have := Finset.single_le_sum (f := fun i => ‖b i‖) (fun i _ => norm_nonneg _)
            (Finset.mem_univ i)
          linarith
      _ ≤ _ := mul_le_mul' le_rfl (hle.trans (eta_le_of_le hL' ε))
  intro x _
  have : Submodule.span ℝ (Set.range b) ≤ Submodule.span ℝ {w | ∃ i, w = b i ∧
      ENNReal.ofReal ‖b i‖ ≤ ENNReal.ofReal ((∑ i, ‖b i‖ + 1) / s0) * eta L' ε} := by
    apply Submodule.span_mono
    rintro w ⟨i, rfl⟩
    exact ⟨i, rfl, hall i⟩
  rw [hspan] at this
  exact this trivial

theorem outFilt_init (c d ℓ : ℕ) (hc : 3 ≤ c) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ L : ModLat c d, L.BitLen ℓ → OutLat L ε r0 := by
  have hn : 1 ≤ nn c d := Nat.mul_pos (Nat.totient_pos.2 (by omega)) hd
  set n := nn c d with hnn
  let T : Set ℝ := {x | ∃ a b : ℤ, b ≠ 0 ∧ |a| < 2 ^ ℓ ∧ |b| < 2 ^ ℓ ∧ x = (a : ℝ) / b}
  have hT : T.Finite := by
    have : T ⊆ (fun p : ℤ × ℤ => (p.1 : ℝ) / p.2) ''
        ((Set.Icc (-(2 ^ ℓ : ℤ)) (2 ^ ℓ) : Set ℤ) ×ˢ (Set.Icc (-(2 ^ ℓ : ℤ)) (2 ^ ℓ) : Set ℤ)) := by
      rintro x ⟨a, b, -, ha, hb, rfl⟩
      refine ⟨(a, b), ⟨?_, ?_⟩, rfl⟩
      · exact ⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩
      · exact ⟨by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2]⟩
    exact Set.Finite.subset ((Set.toFinite _).image _) this
  let g : (Fin n → Fin n → ℝ) → (Fin n → E n) := fun F i => WithLp.toLp 2 (F i)
  let B : Set (Fin n → E n) := {b | ∀ i j, b i j ∈ T}
  have hB : B.Finite := by
    have hfin : (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => T))).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => hT
    refine Set.Finite.subset (hfin.image g) ?_
    intro b hb
    exact ⟨fun i j => b i j, fun i _ j _ => hb i j, rfl⟩
  classical
  let F : (Fin n → E n) → ℝ := fun b =>
    if h : LinearIndependent ℝ b then Classical.choose (outFilt_basis b h hn ε) else 0
  have hF0 : ∀ b, 0 ≤ F b := by
    intro b
    simp only [F]
    split_ifs with h
    · exact (Classical.choose_spec (outFilt_basis b h hn ε)).1.le
    · exact le_rfl
  refine ⟨1 + ∑ b ∈ hB.toFinset, F b, by
    have := Finset.sum_nonneg (fun b (_ : b ∈ hB.toFinset) => hF0 b); linarith, ?_⟩
  intro L hL
  have hLB : L.b ∈ B := by
    intro i j
    obtain ⟨a, b, hb, ha, hb2, h⟩ := hL.1 i j
    exact ⟨a, b, hb, ha, hb2, h⟩
  have hle : F L.b ≤ 1 + ∑ b ∈ hB.toFinset, F b := by
    have := Finset.single_le_sum (f := F) (fun b _ => hF0 b) (hB.mem_toFinset.2 hLB)
    linarith
  have hspec := (Classical.choose_spec (outFilt_basis L.b L.indep hn ε)).2
  have hFb : F L.b = Classical.choose (outFilt_basis L.b L.indep hn ε) := by
    simp [F, L.indep]
  exact outFilt_mono _ le_rfl (hFb ▸ hle) hspec


/-- Rational basis matrix of the integral quaternions (integer or half-integer coordinates). -/
def hurB : Fin 4 → Fin 4 → ℚ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
  ![1/2, 1/2, 1/2, 1/2]]

/-- Matrix of left multiplication by `(-1+i+j+k)/2`. -/
def hurM : Fin 4 → Fin 4 → ℚ := ![![-1/2, -1/2, -1/2, -1/2], ![1/2, -1/2, -1/2, 1/2],
  ![1/2, 1/2, -1/2, -1/2], ![1/2, -1/2, 1/2, -1/2]]

def hurVec : Fin 4 → E 4 := fun i => WithLp.toLp 2 (fun j => (hurB i j : ℝ))

def hurLin : E 4 →ₗ[ℝ] E 4 where
  toFun x := WithLp.toLp 2 (fun i => ∑ j, (hurM i j : ℝ) * x j)
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma hurLin_apply (x : E 4) (i : Fin 4) : hurLin x i = ∑ j, (hurM i j : ℝ) * x j := rfl

def hurIso : E 4 →ₗᵢ[ℝ] E 4 where
  toLinearMap := hurLin
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hurLin_apply, hurM]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

lemma hurIso_apply (x : E 4) (i : Fin 4) : hurIso x i = ∑ j, (hurM i j : ℝ) * x j := rfl

lemma hurIso_single (i j : Fin 4) :
    hurIso (EuclideanSpace.single j 1) i = (hurM i j : ℝ) := by
  rw [hurIso_apply]; simp

lemma hur_indep : LinearIndependent ℝ hurVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h := fun j => congrFun (congrArg (fun v : E 4 => (v : Fin 4 → ℝ)) hg) j
  simp [hurVec, Fin.sum_univ_four, hurB] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp at h0 h1 h2 h3
  intro i
  fin_cases i <;> simp <;> linarith


lemma hurLin_vec (i : Fin 4) : ∃ c : Fin 4 → ℤ, hurIso (hurVec i) = ∑ k, (c k) • hurVec k := by
  fin_cases i
  · refine ⟨![-1, 0, 0, 1], ?_⟩
    ext j; fin_cases j <;> simp [hurIso_apply, hurVec, hurB, hurM, Fin.sum_univ_four] <;> norm_num
  · refine ⟨![0, 0, 1, -1], ?_⟩
    ext j; fin_cases j <;> simp [hurIso_apply, hurVec, hurB, hurM, Fin.sum_univ_four] <;> norm_num
  · refine ⟨![-1, -1, -1, 1], ?_⟩
    ext j; fin_cases j <;> simp [hurIso_apply, hurVec, hurB, hurM, Fin.sum_univ_four] <;> norm_num
  · refine ⟨![-1, 0, 0, 0], ?_⟩
    ext j; fin_cases j <;> simp [hurIso_apply, hurVec, hurB, hurM, Fin.sum_univ_four] <;> norm_num

lemma hur_cyc : Polynomial.aeval hurIso.toLinearMap (Polynomial.cyclotomic 3 ℝ) = 0 := by
  rw [Polynomial.cyclotomic_three]
  simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
  ext x j
  simp only [LinearMap.add_apply, Module.End.pow_apply, Module.End.one_apply, LinearMap.zero_apply,
    LinearIsometry.coe_toLinearMap, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, hurIso_apply, Fin.sum_univ_four, PiLp.add_apply, PiLp.zero_apply]
  fin_cases j <;> simp [hurM] <;> ring

/-- An explicit module lattice with `c = 3`, `d = 2`: the integral quaternions. -/
def hurMod : ModLat 3 2 where
  b := hurVec
  indep := hur_indep
  rat := fun i j => ⟨hurB i j, rfl⟩
  ζ := hurIso
  cyc := hur_cyc
  ratζ := fun i j => ⟨hurM i j, hurIso_single i j⟩
  pres := by
    intro x hx
    have hle : (lat hurVec).map (hurIso.toLinearMap.toAddMonoidHom.toIntLinearMap) ≤ lat hurVec := by
      unfold lat
      rw [Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hurLin_vec i
      show hurIso (hurVec i) ∈ _
      rw [hc]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    exact hle ⟨x, hx, rfl⟩

lemma entry_bits (q : ℚ) (h : q = 0 ∨ q = 1 ∨ q = 1/2 ∨ q = -1/2 ∨ q = -1) :
    ∃ a b : ℤ, b ≠ 0 ∧ |a| < 2 ^ 2 ∧ |b| < 2 ^ 2 ∧ (q : ℝ) = (a : ℝ) / b := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨-1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨-1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma hurB_ok : ∀ i j : Fin 4, hurB i j = 0 ∨ hurB i j = 1 ∨ hurB i j = 1/2 ∨ hurB i j = -1/2 ∨
    hurB i j = -1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [hurB]

lemma hurM_ok : ∀ i j : Fin 4, hurM i j = 0 ∨ hurM i j = 1 ∨ hurM i j = 1/2 ∨ hurM i j = -1/2 ∨
    hurM i j = -1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [hurM]

lemma hur_bits : hurMod.BitLen 2 := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have := entry_bits (hurB i j) (hurB_ok i j)
    simpa [hurMod, hurVec] using this
  · have := entry_bits (hurM i j) (hurM_ok i j)
    have h2 := hurIso_single i j
    obtain ⟨a, b, h1, h3, h4, h5⟩ := this
    exact ⟨a, b, h1, h3, h4, h2.trans h5⟩

/-- Non-vacuity: module lattices exist (`c = 3`, `d = 2`: the order of integral quaternions with integer or half-integer coordinates in `Q^4`, with `ζ` the
left multiplication by `(-1+i+j+k)/2`), and every one of them has an output for a large factor. -/
theorem modLat_nonvac : ∃ L : ModLat 3 2, ∃ ℓ : ℕ, L.BitLen ℓ ∧ ∃ r : ℝ, OutLat L (1 / 2) r := by
  obtain ⟨r0, -, hr⟩ := outFilt_init 3 2 2 le_rfl (by norm_num) (1 / 2) (by norm_num)
  exact ⟨hurMod, 2, hur_bits, r0, hr hurMod hur_bits⟩

end MlweTargets
end
