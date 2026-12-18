import Mathlib
import U12Q2_Defs
import U12Q2_Basic
import U12Q2_Lat
import U12Q2_Num

/-!
# DilateReduce for module lattices: the invariants of the run

The hypotheses of the abstract run are bundled in `Hyps`; the invariant `Inv` collects the content of
Theorem 4.5 (a), (b) and the determinant bookkeeping of (c).
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hypotheses of the abstract run: the standing assumptions on the data and the named statements of
the theory of lattices and of the dilations. -/
structure Hyps (P : Par E) (Th : LatThy E) : Prop where
  n2 : 2 ≤ P.n
  dpos : 0 < P.d
  etapos : 0 < P.η
  b0 : IsBasis P.B0 P.r0
  r0n : P.r0 ≤ P.n
  g0 : GSle P.B0 P.r0 P.G0
  t0 : TStable P.T (lat P.B0 P.r0)
  f21det : Fact21fDet Th
  f21map : Fact21fMap (E := E)
  f21dmap : Fact21fDetMap Th
  l22 : Lemma22 Th
  p33 : Prop33 Th
  p33c : Prop33c Th P.η
  li : LinearImages Th
  l37 : Lemma37b Th P.η
  dil : ModDil P Th
  cnt : CountIneq P.n

/-- The smoothing parameter `s = eta d`. -/
noncomputable def sP (P : Par E) : ℝ := P.η * P.d

/-- The largest `s`-smooth sublattice `L(s)` of the input lattice. -/
noncomputable def Ls (P : Par E) (Th : LatThy E) : Submodule ℤ E := Th.sm (sP P) (lat P.B0 P.r0)

/-- The bound `‖B~‖ ≤ 2 h d` after a dilation. -/
noncomputable def G2 (P : Par E) : ℝ := 2 * hh P.n * P.d

/-- The bound `‖B~‖ ≤ 2^{(n-1)/2} 2 d` at a call. -/
noncomputable def Gc (P : Par E) : ℝ := (Real.sqrt 2) ^ (P.n - 1) * (2 * P.d)

lemma hh_eq (n : ℕ) (hn : 1 ≤ n) : hh n = 2 * (Real.sqrt 2) ^ (n - 1) := by
  unfold hh
  have : n + 1 = (n - 1) + 2 := by omega
  rw [this, pow_add, Real.sq_sqrt (by norm_num)]; ring

lemma G2_eq {P : Par E} (hn : 1 ≤ P.n) : G2 P = 2 * Gc P := by
  unfold G2 Gc; rw [hh_eq _ hn]; ring

lemma Gc_le_G2 {P : Par E} (hn : 1 ≤ P.n) (hd : 0 < P.d) : Gc P ≤ G2 P := by
  rw [G2_eq hn]
  have : 0 ≤ Gc P := by unfold Gc; positivity
  linarith

/-- The invariant of the run. -/
structure Inv (P : Par E) (Th : LatThy E) (S : St E) : Prop where
  basis : IsBasis S.B S.r
  tst : TStable P.T (lat S.B S.r)
  ainv : ∀ y, ‖S.A.symm y‖ ≤ ‖y‖
  prim : Prim (img S.A.symm.toLinearMap (lat S.B S.r)) (lat P.B0 P.r0)
  gs0 : GSle S.B S.r (max P.G0 (G2 P))
  calls_le : S.calls ≤ S.J + 1
  calls_run : S.st = Status.run → S.calls = S.J
  J_le : S.J ≤ 3 * P.n ^ 2
  r_le : S.r ≤ P.n
  adm : S.st = Status.run → S.pre = false → 1 ≤ S.r ∧ Siegel S.B S.r ∧ GSle S.B S.r (Gc P)
  fstB : S.fst = true → GSle S.B S.r (G2 P)
  nofst : S.fst = false → S.J = 0 ∧ S.A = LinearEquiv.refl ℝ E ∧ S.calls = 0
  smb : S.ok → img S.A.toLinearMap (Ls P Th) ≤ lat S.B S.r ∧
    ∀ y ∈ span ℝ (Ls P Th : Set E), ‖S.A y‖ ^ 2 ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) ^ S.J * ‖y‖ ^ 2
  fst1 : S.fst = true → HasBasis S.L1 ∧ Prim S.L1 (lat P.B0 P.r0) ∧ (S.ok → Ls P Th ≤ S.L1) ∧
    rk S.L1 = S.r1 ∧ S.r ≤ S.r1 ∧ S.r1 ≤ P.n
  detInv : S.fst = true → S.ok →
    Th.det S.L1 * (1.97 : ℝ) ^ S.J ≤ Th.det (lat S.B S.r) * G2 P ^ (S.r1 - S.r)

end U12Q2
