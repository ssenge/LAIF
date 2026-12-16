import U07T2_Partial

/-!
# Non-vacuity for universal forgery with a partial last block

Toy instance over `K = ZMod 2` with a rest consisting of a single partial block of one bit.
The block function is constant, so it is not a permutation, and the keystream is the identity on
the middle value: the instance shows that the hypotheses of `thm2_partial` hold together, that
the nonzero shift changes the ciphertext, and that the identity fails for a shift outside `S`.
-/
namespace U07T2

open SimonHCTR

/-- One bit of padding content, as an element of `ZMod 2`. -/
def padOne : Part 1 →+ ZMod 2 := Pi.evalAddMonoidHom (fun _ => ZMod 2) 0

/-- A toy key with a one-bit partial last block and no full block. -/
def toyKey : PKey (ZMod 2) (Rest (ZMod 2) 0 1) where
  E := fun _ => 0
  Einv := fun _ => 0
  L := 0
  X := fun S => (0, fun _ => S)
  c := 0
  lam := lamPart 0 1 1 padOne

/-- A nonzero element of the hidden subgroup of `toyKey`. -/
def toyShift : ZMod 2 × Rest (ZMod 2) 0 1 := (1, (0, fun _ => 1))

theorem toyShift_mem : toyShift ∈ toyKey.S :=
  (toyKey.mem_S).2 ⟨(0, fun _ => 1), by
    simp [toyShift, toyKey, lamPart, padOne]; rfl⟩

theorem toyShift_ne : toyShift ≠ 0 := by decide

/-- The hypotheses of the theorem hold together and its conclusion is inhabited. -/
theorem thm2_partial_content :
    (∃ s ∈ toyKey.S, s ≠ 0) ∧ ∀ s ∈ toyKey.S, s ≠ 0 → ∀ P : ZMod 2 × Rest (ZMod 2) 0 1,
      P + s ≠ P ∧ toyKey.enc P.1 P.2 = toyKey.enc (P + s).1 (P + s).2 + s ∧
        toyKey.dec P.1 P.2 = toyKey.dec (P + s).1 (P + s).2 + s :=
  thm2_partial (Or.inr le_rfl) toyKey

/-- The nonzero shift changes the ciphertext of a target, so the forgery is not trivial. -/
theorem toy_enc_changes :
    toyKey.enc (0 + toyShift.1) (0 + toyShift.2) ≠ toyKey.enc 0 0 := by
  decide +kernel

/-- A shift outside the hidden subgroup breaks the identity. -/
theorem toy_outside_fails :
    ∃ s : ZMod 2 × Rest (ZMod 2) 0 1, s ∉ toyKey.S ∧ ∃ P : ZMod 2 × Rest (ZMod 2) 0 1,
      toyKey.enc P.1 P.2 ≠ toyKey.enc (P + s).1 (P + s).2 + s := by
  refine ⟨(0, (0, fun _ => 1)), ?_, 0, ?_⟩
  · intro h
    obtain ⟨δ, hδ⟩ := (toyKey.mem_S).1 h
    have h2 := congrArg (fun x => x.2.2 0) hδ
    have h1 := congrArg Prod.fst hδ
    simp only at h1 h2
    have hd : δ.2 0 = 1 := h2
    simp [toyKey, lamPart, padOne, hd, lamPoly_apply] at h1
  · decide +kernel

end U07T2
