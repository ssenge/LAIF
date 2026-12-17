import U07Y_Generic

/-!
# Orthogonality of measurements of a binary oracle circuit

The input begins at zero. The output is constant on the kernel of an
additive map and zero elsewhere. For a coordinate projection this is a
plus state on the omitted bits and zero on the retained bits, up to scale.
-/

open SimonHCTR.Simon Targets.Circuit

namespace U07Y

variable {D m : ℕ}

/-- A nonzero probability implies orthogonality to every period of the
retained output. The common amplitude on the initial kernel is arbitrary. -/
theorem gate_sample_orthogonal (f : Vec D → Vec D) (π : Vec D →+ Vec m) (c : ℂ)
    (S : Submodule (ZMod 2) (Vec D))
    (hinv : ∀ s ∈ S, ∀ x, π (f (x + s) + (x + s)) = π (f x + x))
    (y : Vec D) (hy : gateProb (liftOutput π c ket0) (xorCircuit f) y ≠ 0) :
    y ∈ perp S := by
  by_contra hout
  have hoff : ¬ ∀ s ∈ S, s ⬝ᵥ y = 0 := by
    intro h
    apply hout
    refine mem_perp.mpr fun s hs => ?_
    rw [dotProduct_comm]
    exact h s hs
  have hz := simonProb_eq_zero (fun x => π (f x + x)) S hinv y hoff
  rw [← gateProb_simon, gateProb, Finset.sum_sq_eq_zero_iff] at hz
  apply hy
  rw [gateProb, run_xorCircuit, simon_lift, Finset.sum_sq_eq_zero_iff]
  intro z _
  have h := norm_eq_zero.mp (hz (π z) (Finset.mem_univ _))
  simp only [liftOutput, h, mul_zero, norm_zero]

/-- With both registers initially zero, the periods are those of the full
output after the controlled gates. -/
theorem gate_sample_ket0 (f : Vec D → Vec D) (S : Submodule (ZMod 2) (Vec D))
    (hinv : ∀ s ∈ S, ∀ x, f (x + s) + (x + s) = f x + x)
    (y : Vec D) (hy : gateProb ket0 (xorCircuit f) y ≠ 0) :
    y ∈ perp S := by
  refine gate_sample_orthogonal f (AddMonoidHom.id (Vec D)) 1 S hinv y ?_
  have h : liftOutput (AddMonoidHom.id (Vec D)) 1 ket0 = ket0 := by
    funext p
    obtain ⟨x, z⟩ := p
    exact one_mul _
  rwa [h]

/-- With one input bit, the identity oracle yields the zero sample under
full translation invariance. The zero oracle permits the nonorthogonal
sample one when that invariance is absent. -/
theorem gate_sample_orthogonal_content :
    let S : Submodule (ZMod 2) (Vec 1) := ⊤
    ((∀ s ∈ S, ∀ x : Vec 1, id (x + s) + (x + s) = id x + x) ∧
      gateProb ket0 (xorCircuit (id : Vec 1 → Vec 1)) 0 ≠ 0 ∧ (0 : Vec 1) ∈ perp S) ∧
    (¬ (∀ s ∈ S, ∀ x : Vec 1, (0 : Vec 1) + (x + s) = 0 + x)) ∧
      gateProb ket0 (xorCircuit (fun _ : Vec 1 => 0)) 1 ≠ 0 ∧ (1 : Vec 1) ∉ perp S := by
  dsimp only
  have hself (x : Vec 1) : x + x = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero (x i)
  have hg (f : Vec 1 → Vec 1) (y : Vec 1) :
      gateProb ket0 (xorCircuit f) y = simonProb (fun x => f x + x) y := by
    simp only [gateProb, run_xorCircuit]
    exact gateProb_simon _ _
  refine ⟨⟨?_, ?_, zero_mem_perp _⟩, ?_, ?_, ?_⟩
  · intro s _ x
    exact (hself _).trans (hself x).symm
  · rw [hg]
    intro h
    rw [simonProb, Finset.sum_sq_eq_zero_iff] at h
    have hz := h 0 (Finset.mem_univ _)
    simp [hself, sum_chi_all] at hz
  · intro h
    have hz := h 1 Submodule.mem_top 0
    have hb := congrFun hz 0
    simp at hb
  · rw [hg]
    intro h
    rw [simonProb, Finset.sum_sq_eq_zero_iff] at h
    have hz := h 0 (Finset.mem_univ _)
    rw [Finset.sum_filter] at hz
    simp [chi] at hz
  · intro h
    have hz := mem_perp.mp h 1 Submodule.mem_top
    exact (by decide : ((1 : Vec 1) ⬝ᵥ 1 : ZMod 2) ≠ 0) hz

end U07Y
