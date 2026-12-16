import Mathlib
import CycA
import CycF
import U12L22_Setup
import U12L22_Det
import U12L22_Ring
import U12L22_Mod
import U12L22_Gen
import U12L22_Free

/-!
# Lemma 22(a): the probability that the determinant is prime to `q`

A uniform `g` has coordinates `x i l` in `{0, ..., q-1}`, independent and uniform. The proportion of such `g` whose
determinant is prime to `q` equals the proportion of invertible matrices in `R_q^{k×k}`.
-/

open Polynomial Finset

namespace U12L22

noncomputable section

variable {L : CycA.EucLat} {c k : ℕ} [NeZero c]

/-- The vector with coordinates `x i l`, `l` running over the basis. -/
def gOf {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L.Λ) (q : ℕ) (x : Fin k → ι → Fin q) :
    Fin k → L.Λ := fun i => ∑ l, (((x i l : Fin q) : ℕ) : ℤ) • b l

lemma coordMod_gOf {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L.Λ) (q : ℕ)
    (x : Fin k → ι → Fin q) (i : Fin k) (l : ι) :
    coordMod b q (gOf b q x i) l = (((x i l : Fin q) : ℕ) : ZMod q) := by
  simp [gOf, coordMod_apply, map_sum, Finsupp.single_apply]

/-- The class of `g(x)` in `M/qM`. -/
def clsOf (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ) (q : ℕ)
    (x : Fin k → (Fin k × Fin (Nat.totient c)) → Fin q) : Fin k → MQ M q :=
  fun i => Submodule.Quotient.mk (toR M (gOf b q x i))

lemma clsOf_injective (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ)
    (q : ℕ) [NeZero q] : Function.Injective (clsOf M b q) := by
  intro x x' h
  funext i l
  have h1 := congrFun h i
  unfold clsOf at h1
  rw [Submodule.Quotient.eq] at h1
  obtain ⟨y, hy⟩ := (mem_qsmul_iff M q _).1 h1
  have h2 : coordMod b q (gOf b q x i - gOf b q x' i) = 0 :=
    (coordMod_eq_zero_iff b q _).2 ⟨y, hy⟩
  have h3 := congrFun h2 l
  rw [map_sub, Pi.sub_apply, coordMod_gOf, coordMod_gOf, Pi.zero_apply, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff'] at h3
  apply Fin.ext
  rwa [Nat.mod_eq_of_lt (x i l).2, Nat.mod_eq_of_lt (x' i l).2] at h3

lemma clsOf_bijective (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ)
    (q : ℕ) [NeZero q] : Function.Bijective (clsOf M b q) := by
  refine (clsOf_injective M b q).bijective_of_nat_card_le ?_
  rw [Nat.card_eq_fintype_card (α := Fin k → (Fin k × Fin (Nat.totient c)) → Fin q),
    Nat.card_fun, natCard_MQ M q b]
  simp [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, ← pow_mul]

open Classical in
/-- the number of `x` with determinant prime to `q` equals the number of generating tuples in `M/qM`. -/
lemma card_good_eq (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ)
    (q : ℕ) [NeZero q] :
    (univ.filter fun x : Fin k → (Fin k × Fin (Nat.totient c)) → Fin q =>
        IsCoprime (Dmat M b (gOf b q x)).det (q : ℤ)).card =
      (univ.filter fun g : Fin k → MQ M q => CycF.Generates (A := Rq c q) g).card := by
  refine Finset.card_equiv (Equiv.ofBijective _ (clsOf_bijective M b q)) ?_
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.ofBijective_apply]
  rw [isCoprime_det_iff_span, ← span_Rq_eq_top_iff]
  rfl

open Classical in
/-- **Lemma 22(a), counting.** The number of `x` with determinant prime to `q`, relative to all `x`, equals the
proportion of invertible matrices of `R_q^{k×k}` (cross-multiplied). -/
theorem lemma22a_eq_det (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ)
    (q : ℕ) [NeZero q] :
    (univ.filter fun x : Fin k → (Fin k × Fin (Nat.totient c)) → Fin q =>
        IsCoprime (Dmat M b (gOf b q x)).det (q : ℤ)).card * (Fintype.card (Rq c q)) ^ (k * k) =
      (univ.filter fun G : Matrix (Fin k) (Fin k) (Rq c q) => IsUnit G.det).card *
        q ^ (k * (k * Nat.totient c)) := by
  obtain ⟨e⟩ := freeMQ M q b
  have hV : Fintype.card (MQ M q) = q ^ (k * Nat.totient c) := by
    rw [← Nat.card_eq_fintype_card, natCard_MQ M q b]
  rw [card_good_eq]
  have := CycF.lemma22a_count e
  rw [hV, ← pow_mul, mul_comm (k * Nat.totient c) k] at this
  exact this

open Classical in
/-- **Lemma 22(a), probability.** The proportion of `x` with determinant prime to `q` is at least `bound` when the
proportion of invertible matrices of `R_q^{k×k}` is. -/
theorem lemma22a_prob_det (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ)
    (q : ℕ) [NeZero q] (bound : ℝ) (h13 : CycF.Lemma13b (Rq c q) k bound) :
    bound ≤ ((univ.filter fun x : Fin k → (Fin k × Fin (Nat.totient c)) → Fin q =>
        IsCoprime (Dmat M b (gOf b q x)).det (q : ℤ)).card : ℝ) / (q : ℝ) ^ (k * (k * Nat.totient c)) := by
  obtain ⟨e⟩ := freeMQ M q b
  have hV : Fintype.card (MQ M q) = q ^ (k * Nat.totient c) := by
    rw [← Nat.card_eq_fintype_card, natCard_MQ M q b]
  rw [card_good_eq]
  have := CycF.lemma22a_prob e bound h13
  rw [hV] at this
  have h2 : ((q ^ (k * Nat.totient c) : ℕ) : ℝ) ^ k = (q : ℝ) ^ (k * (k * Nat.totient c)) := by
    push_cast; rw [← pow_mul, mul_comm (k * Nat.totient c) k]
  rw [h2] at this
  exact this

end

end U12L22
