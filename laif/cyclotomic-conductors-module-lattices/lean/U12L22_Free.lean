import Mathlib
import CycA
import CycF
import U12L22_Setup
import U12L22_Det
import U12L22_Ring
import U12L22_Mod
import U12L22_Gen

/-!
# Lemma 22(a): `M/qM` is a free `R_q`-module of rank `k`

Cardinalities of `R_q` and `M/qM` from the coordinates, and the isomorphism
`R_q^k ≅ M/qM` given by a generating tuple.
-/

open Polynomial

namespace U12L22

noncomputable section

section card

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- coordinates modulo `q` -/
def cmod (B : Module.Basis ι ℤ X) (q : ℕ) : X →ₗ[ℤ] (ι → ZMod q) :=
  LinearMap.pi fun l => (Int.castAddHom (ZMod q)).toIntLinearMap ∘ₗ B.coord l

lemma cmod_apply (B : Module.Basis ι ℤ X) (q : ℕ) (x : X) (l : ι) :
    cmod B q x l = ((B.repr x l : ℤ) : ZMod q) := rfl

lemma cmod_surjective (B : Module.Basis ι ℤ X) (q : ℕ) : Function.Surjective (cmod B q) := by
  intro f
  refine ⟨∑ l, ((f l).cast : ℤ) • B l, ?_⟩
  ext l
  simp [cmod_apply, Finsupp.single_apply]

lemma cmod_eq_zero_iff (B : Module.Basis ι ℤ X) (q : ℕ) (x : X) :
    cmod B q x = 0 ↔ ∃ y : X, (q : ℤ) • y = x := by
  constructor
  · intro h
    refine ⟨∑ l, (B.repr x l / q) • B l, ?_⟩
    apply B.ext_elem
    intro l
    have := congrFun h l
    rw [cmod_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    simp [Finsupp.single_apply, Int.mul_ediv_cancel' this]
  · rintro ⟨y, rfl⟩
    ext l
    simp [cmod_apply]

/-- `|X / P| = q^{rank}` when `P` is the set of multiples of `q`. -/
lemma natCard_quot (q : ℕ) [NeZero q] (B : Module.Basis ι ℤ X) (P : Submodule R X)
    (hP : ∀ x, x ∈ P ↔ ∃ y : X, (q : ℤ) • y = x) : Nat.card (X ⧸ P) = q ^ Fintype.card ι := by
  have hker : LinearMap.ker (cmod B q) = P.restrictScalars ℤ := by
    ext x
    rw [LinearMap.mem_ker, cmod_eq_zero_iff, Submodule.restrictScalars_mem, hP]
  let e : (X ⧸ P) ≃ₗ[ℤ] (ι → ZMod q) :=
    (Submodule.Quotient.restrictScalarsEquiv ℤ P).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans ((cmod B q).quotKerEquivOfSurjective (cmod_surjective B q)))
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end card

variable {L : CycA.EucLat} {c k : ℕ} [NeZero c]

lemma qIdeal_mem_iff (q : ℕ) (x : Rc c) : x ∈ qIdeal c q ↔ ∃ y : Rc c, (q : ℤ) • y = x := by
  unfold qIdeal
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [zsmul_eq_mul]; simp [mul_comm]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [zsmul_eq_mul]; simp [mul_comm]⟩

lemma natCard_Rq (q : ℕ) [NeZero q] : Nat.card (Rq c q) = q ^ Nat.totient c := by
  have := natCard_quot (R := Rc c) (X := Rc c) q (AdjoinRoot.powerBasis' (cyclotomic.monic c ℤ)).basis
    (qIdeal c q) (qIdeal_mem_iff q)
  rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic] at this
  exact this

lemma natCard_MQ (M : CycA.ModLat L c k) (q : ℕ) [NeZero q] (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ) :
    Nat.card (MQ M q) = q ^ (k * Nat.totient c) := by
  have := natCard_quot (R := Rc c) (X := RMod M) q b (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M)))
    (fun x => mem_qsmul_iff M q x)
  simpa using this

instance finiteRq (q : ℕ) [NeZero q] : Finite (Rq c q) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_Rq]; exact pow_ne_zero _ (NeZero.ne q))

instance finiteMQ (M : CycA.ModLat L c k) (q : ℕ) [NeZero q] : Finite (MQ M q) := by
  have := natCard_quot (R := Rc c) (X := RMod M) q (Module.finBasis ℤ L.Λ)
    (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))) (fun x => mem_qsmul_iff M q x)
  exact Nat.finite_of_card_ne_zero (by rw [this]; exact pow_ne_zero _ (NeZero.ne q))

instance fintypeRq (q : ℕ) [NeZero q] : Fintype (Rq c q) := Fintype.ofFinite _

instance fintypeMQ (M : CycA.ModLat L c k) (q : ℕ) [NeZero q] : Fintype (MQ M q) := Fintype.ofFinite _

/-- A tuple `g` with `span_R(g) + qM = M` gives an isomorphism `R_q^k ≅ M/qM`, `c ↦ ∑ c_i g_i`. -/
theorem linComb_bijective (M : CycA.ModLat L c k) (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ) (g : Fin k → L.Λ)
    (hg : Submodule.span (Rc c) (Set.range fun i => toR M (g i)) ⊔
      (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))) = ⊤) :
    Function.Bijective (Fintype.linearCombination (Rq c q)
      (fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q)) :
        (Fin k → Rq c q) →ₗ[Rq c q] MQ M q) := by
  have hspan := (span_Rq_eq_top_iff M q g).2 hg
  have hsurj : Function.Surjective (Fintype.linearCombination (Rq c q)
      (fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q))) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hspan
  have hcard : Nat.card (Fin k → Rq c q) = Nat.card (MQ M q) := by
    rw [natCard_MQ M q b, Nat.card_fun, natCard_Rq, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← pow_mul, mul_comm]
  exact hsurj.bijective_of_nat_card_le hcard.le

/-- Lemma 22(a), first claim: `M/qM` is a free `R_q`-module of rank `k`. -/
theorem freeMQ (M : CycA.ModLat L c k) (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ) :
    Nonempty (MQ M q ≃ₗ[Rq c q] (Fin k → Rq c q)) := by
  obtain ⟨g, hg⟩ := exists_gen M q (NeZero.ne q)
  exact ⟨(LinearEquiv.ofBijective _ (linComb_bijective M q b g hg)).symm⟩

end

end U12L22
