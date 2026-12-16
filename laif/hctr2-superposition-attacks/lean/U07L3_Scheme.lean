import Mathlib
import SimonHCTR.Shift
import U07L3_Algebra

/-!
# HCTR++ Lemma 3: the shift identities for the hidden subgroup

The scheme is the abstract HCTR++ instance `SimonHCTR.HCTRppKey` whose hash linear parts are
the POLYVAL parts of a rest of two (resp. one) hash blocks over the field `F`,
transported to pairs of halves by `ι : F ≃+ K × K`.
-/

set_option linter.unusedSectionVars false

namespace U07L3

open SimonHCTR

section Scheme

variable {K F : Type*} [CommRing K] [CharP K 2] [Field F] [CharP F 2] (ι : F ≃+ K × K)

/-- Rests of two blocks as elements of `F × F`. -/
def toF2 : (Fin 2 → K × K) →+ F × F :=
  AddMonoidHom.prod (ι.symm.toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => K × K) 0))
    (ι.symm.toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => K × K) 1))

/-- The linear part `δ ↦ δ₁ w² + δ₂ w` of a rest of two hash blocks, in halves. -/
def Lam2 (w : F) : (Fin 2 → K × K) →+ K × K :=
  ι.toAddMonoidHom.comp ((lamHom w).comp (toF2 ι))

/-- The linear part `δ ↦ δ w` of a rest of one hash block, in halves. -/
def Lam1 (w : F) : (Fin 1 → K × K) →+ K × K :=
  ι.toAddMonoidHom.comp ((lam1Hom w).comp
    (ι.symm.toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : Fin 1 => K × K) 0)))

/-- HCTR++ with a rest of two hash blocks and hash keys `w₁, w₂`. -/
def key2 (w1 w2 : F) (c1 c2 : K × K) (Fm Gm : K → K → K) (KS : K → Fin 2 → K × K) :
    HCTRppKey K 2 where
  c1 := c1
  c2 := c2
  Λ1 := Lam2 ι w1
  Λ2 := Lam2 ι w2
  F := Fm
  G := Gm
  KS := KS

/-- HCTR++ with a rest of one hash block. -/
def key1 (w1 w2 : F) (c1 c2 : K × K) (Fm Gm : K → K → K) (KS : K → Fin 1 → K × K) :
    HCTRppKey K 1 where
  c1 := c1
  c2 := c2
  Λ1 := Lam1 ι w1
  Λ2 := Lam1 ι w2
  F := Fm
  G := Gm
  KS := KS

/-- The rest `(d₁, d₂) ∈ F²` as two blocks of halves. -/
def rest2 (d1 d2 : F) : Fin 2 → K × K := ![ι d1, ι d2]

theorem toF2_rest2 (d1 d2 : F) : toF2 ι (rest2 ι d1 d2) = (d1, d2) := by
  simp [toF2, rest2]

theorem Lam2_rest2 (w d1 d2 : F) : Lam2 ι w (rest2 ι d1 d2) = ι (lamHom w (d1, d2)) := by
  simp [Lam2, toF2_rest2]

theorem Lam1_one (w d : F) : Lam1 ι w ![ι d] = ι (d * w) := by
  simp [Lam1, lam1Hom]

variable (w1 w2 : F) (c1 c2 : K × K) (Fm Gm : K → K → K) (KS : K → Fin 2 → K × K)

/-- (A1), encryption: for `(a, d₁, d₂)` in the hidden subgroup,
`Enc(b₁ + a, R + δ) = Enc(b₁, R) + (a, δ)`. -/
theorem enc_shift_SP {a : K} {d1 d2 : F} (hs : (a, d1, d2) ∈ SP ι w1 w2) (b1 : K)
    (R : Fin 2 → K × K) :
    (key2 ι w1 w2 c1 c2 Fm Gm KS).enc (b1 + a) (R + rest2 ι d1 d2) =
      (key2 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R + (a, rest2 ι d1 d2) := by
  obtain ⟨h1, h2⟩ := (mem_SP ι).mp hs
  have e1 : (key2 ι w1 w2 c1 c2 Fm Gm KS).Λ1 (rest2 ι d1 d2) = (a, 0) := by
    simp only [key2]; rw [Lam2_rest2]; exact h2
  have e2 : (key2 ι w1 w2 c1 c2 Fm Gm KS).Λ1 (rest2 ι d1 d2) =
      (key2 ι w1 w2 c1 c2 Fm Gm KS).Λ2 (rest2 ι d1 d2) := by
    simp only [key2]; rw [Lam2_rest2, Lam2_rest2, h1]
  have := (key2 ι w1 w2 c1 c2 Fm Gm KS).enc_shift b1 R (rest2 ι d1 d2) e2
    (by rw [e1])
  rw [e1] at this
  exact this

/-- (A1), decryption (the encryption map with the two hash keys exchanged). -/
theorem dec_shift_SP {a : K} {d1 d2 : F} (hs : (a, d1, d2) ∈ SP ι w1 w2) (b : K)
    (R : Fin 2 → K × K) :
    (key2 ι w1 w2 c1 c2 Fm Gm KS).dec (b + a) (R + rest2 ι d1 d2) =
      (key2 ι w1 w2 c1 c2 Fm Gm KS).dec b R + (a, rest2 ι d1 d2) := by
  obtain ⟨h1, h2⟩ := (mem_SP ι).mp hs
  have e1 : (key2 ι w1 w2 c1 c2 Fm Gm KS).Λ2 (rest2 ι d1 d2) = (a, 0) := by
    simp only [key2]; rw [Lam2_rest2, ← h1]; exact h2
  have e2 : (key2 ι w1 w2 c1 c2 Fm Gm KS).Λ1 (rest2 ι d1 d2) =
      (key2 ι w1 w2 c1 c2 Fm Gm KS).Λ2 (rest2 ι d1 d2) := by
    simp only [key2]; rw [Lam2_rest2, Lam2_rest2, h1]
  have := (key2 ι w1 w2 c1 c2 Fm Gm KS).dec_shift b R (rest2 ι d1 d2) e2
    (by rw [e1])
  rw [e1] at this
  exact this

/-- (A5): decryption is the inverse of encryption, when `Gm r` inverts `Fm r`. -/
theorem dec_enc_key2 (hGF : ∀ r p, Gm r (Fm r p) = p) (hFG : ∀ r q, Fm r (Gm r q) = q)
    (b1 : K) (R : Fin 2 → K × K) :
    (key2 ι w1 w2 c1 c2 Fm Gm KS).dec ((key2 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R).1
      ((key2 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R).2 = (b1, R) :=
  HCTRppKey.dec_enc _ hGF hFG b1 R

/-- (A5): the hidden subgroup is symmetric in the two hash keys. -/
theorem SP_symm : SP ι w1 w2 = SP ι w2 w1 := by
  ext ⟨a, d1, d2⟩
  rw [mem_SP, mem_SP]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [← h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [← h1]; exact h2⟩

end Scheme

section One

variable {K F : Type*} [CommRing K] [CharP K 2] [Field F] [CharP F 2] (ι : F ≃+ K × K)
variable (w1 w2 : F) (c1 c2 : K × K) (Fm Gm : K → K → K) (KS : K → Fin 1 → K × K)

/-- (B1): with one hash block, for `(a, d)` in `S₁(w₁)` the rest of the encryption is shifted
by `d`. -/
theorem enc_rest_shift_S1 {a : K} {d : F} (hs : (a, d) ∈ S1 ι w1) (b1 : K)
    (R : Fin 1 → K × K) :
    ((key1 ι w1 w2 c1 c2 Fm Gm KS).enc (b1 + a) (R + ![ι d])).2 =
      ((key1 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R).2 + ![ι d] := by
  have e1 : (key1 ι w1 w2 c1 c2 Fm Gm KS).Λ1 ![ι d] = (a, 0) := by
    simp only [key1]; rw [Lam1_one]; exact (mem_S1 ι).mp hs
  have := (key1 ι w1 w2 c1 c2 Fm Gm KS).enc_rest_shift b1 R ![ι d] (by rw [e1])
  rw [e1] at this
  exact this

/-- (B3): the same for decryption with `S₁(w₂)`. -/
theorem dec_rest_shift_S1 {a : K} {d : F} (hs : (a, d) ∈ S1 ι w2) (b : K)
    (R : Fin 1 → K × K) :
    ((key1 ι w1 w2 c1 c2 Fm Gm KS).dec (b + a) (R + ![ι d])).2 =
      ((key1 ι w1 w2 c1 c2 Fm Gm KS).dec b R).2 + ![ι d] := by
  have e1 : (key1 ι w1 w2 c1 c2 Fm Gm KS).Λ2 ![ι d] = (a, 0) := by
    simp only [key1]; rw [Lam1_one]; exact (mem_S1 ι).mp hs
  have := (key1 ι w1 w2 c1 c2 Fm Gm KS).dec_rest_shift b R ![ι d] (by rw [e1])
  rw [e1] at this
  exact this

end One

end U07L3
