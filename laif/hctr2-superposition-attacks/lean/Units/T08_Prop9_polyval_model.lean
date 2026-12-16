import Mathlib
import HctrF
import Targets.Common

/-!
# T08 Proposition 9: the model `HctrF.Model` is the POLYVAL hash of HCTR++

Statement: the abstract model `HctrF.Model` of the hashes and block constants of HCTR++ is
realised by the Horner (POLYVAL) hash over a field `F` of characteristic two, with `F ≃+ K × K`:
the counter constants `idx i` are the bit strings with value `i + 1` (`1, x, 1 + x, x^2, ...`
for a block element `x` with `1, x, x^2` independent), the hash of the middle value `cc` under
the point `w` and a tweak of `t` blocks is `horner w (tweak ++ [cc])`, the hash of the key
`k` with the length block first is `horner (ι⁻¹ k · ξ) [lk, r]`, and a one-block rest `R` hashed
under `w` after a prefix `pre` (length block and tweak) gives `c(w) + Λ_w R` with
`c(w) = horner w pre · w` independent of `R`. The tweak length is arbitrary.

Proof: README, Section 1 (HCTR++ paragraph) and Section 4,
Proposition 9 proof sketch; the accompanying paper, Section 2 (equations of
HCTR++) and Proposition `hctrpp` ("The tweak enters only through constants").
Existing pieces: `HctrF.Model`, `HctrF.uvF`, `HctrF.rjF`, `HctrE.polyHash`, `lamPoly_one`.
-/

open SimonHCTR HctrE HctrF

namespace Targets

variable {K F : Type} [CommRing K] [CharP K 2] [Field F] [CharP F 2]

theorem horner_append (w : F) (a b : List F) :
    horner w (a ++ b) = horner w a * w ^ b.length + horner w b := by
  have key : ∀ (s : F) (b : List F),
      b.foldl (fun s b => (s + b) * w) s = s * w ^ b.length + horner w b := by
    intro s b
    induction b generalizing s with
    | nil => simp [horner]
    | cons y t ih =>
      have h1 := ih ((s + y) * w)
      have h2 := ih ((0 + y) * w)
      have h3 : horner w (y :: t) = t.foldl (fun s b => (s + b) * w) ((0 + y) * w) := rfl
      simp only [List.foldl_cons, List.length_cons]
      rw [h1, h3, h2]; ring
  unfold horner
  rw [List.foldl_append, key]
  simp [horner]


theorem exists_model_polyval (ι : F ≃+ K × K) (x : K)
    (hx : ∀ i j : Fin 6, bitConst x (i + 1) = bitConst x (j + 1) → i = j)
    (ξ lk : F) (hξ : ξ ≠ 0) (hlk : lk ≠ 0) (pre pre2 : List F) :
    ∃ M : HctrF.Model K F, M.Good ∧ M.ξ = ξ ∧ M.lk = lk ∧
      (∀ i : Fin 6, M.idx i = bitConst x (i + 1)) ∧
      (∀ k r, uvF ι M k r = ι (horner (wOf ι M k) [lk, pad ι r])) ∧
      (∀ (h : Fin 4 → K) c, rjF ι M h c =
        ι (horner ((ι.symm (h 0, h 1) + ι.symm (h 2, h 3)) * ξ) (pre2 ++ [pad ι c]))) ∧
      (∀ (w : F) (R : K × K),
        ι (horner w (pre ++ [ι.symm R])) = ι (M.cT w) + polyHash ι 1 w (fun _ => R)) := by
  refine ⟨{ idx := fun i => bitConst x (i + 1)
            idx_inj := ?_
            idx_sum := ?_
            ξ := ξ
            lk := lk
            cT := fun w => horner w pre * w
            cT2 := fun w => horner w pre2 * w }, ⟨hξ, hlk⟩, rfl, rfl, fun i => rfl, ?_, ?_, ?_⟩
  · exact fun i j h => hx i j h
  · simp (config := {decide := true}) [bitConst]
  · intro k r
    simp [uvF, wOf, horner]
    rw [← map_add]; congr 1; ring
  · intro h c
    simp only [rjF, horner_append]
    simp [horner]
  · intro w R
    simp only [horner_append, polyHash, AddMonoidHom.mk'_apply, lamPoly_one, ← map_add]
    simp [horner]


/-- Non-vacuity and failure: such `x` exists over `GaloisField 2 128`; and if `x` is `1` the six
constants are not distinct, so `hx` is needed. -/
theorem exists_model_polyval_content :
    (∃ (K : Type) (_ : CommRing K) (_ : CharP K 2) (x : K),
        ∀ i j : Fin 6, bitConst x (i + 1) = bitConst x (j + 1) → i = j) ∧
    (∃ (K : Type) (_ : CommRing K) (_ : CharP K 2),
        ¬ ∀ i j : Fin 6, bitConst (1 : K) (i + 1) = bitConst (1 : K) (j + 1) → i = j) := by
  refine ⟨⟨Polynomial (ZMod 2), inferInstance, inferInstance, Polynomial.X, ?_⟩,
    ⟨ZMod 2, inferInstance, inferInstance, ?_⟩⟩
  · intro i j h
    have hc : ∀ n : ℕ, ∀ k : Fin 3,
        (bitConst (Polynomial.X : Polynomial (ZMod 2)) n).coeff (k : ℕ) =
          if n.testBit k then 1 else 0 := by
      intro n k
      fin_cases k <;>
        by_cases h0 : n.testBit 0 <;> by_cases h1 : n.testBit 1 <;> by_cases h2 : n.testBit 2 <;>
        simp [bitConst, h0, h1, h2, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have h0 := hc ((i : ℕ) + 1) 0
    have h1 := hc ((i : ℕ) + 1) 1
    have h2 := hc ((i : ℕ) + 1) 2
    rw [h] at h0 h1 h2
    have g0 := hc ((j : ℕ) + 1) 0
    have g1 := hc ((j : ℕ) + 1) 1
    have g2 := hc ((j : ℕ) + 1) 2
    rw [g0] at h0
    rw [g1] at h1
    rw [g2] at h2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    revert h0 h1 h2
    fin_cases i <;> fin_cases j <;> simp (config := {decide := true})
  · intro h
    have := h 0 1 (by decide)
    exact absurd this (by decide)


end Targets
