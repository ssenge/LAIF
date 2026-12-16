import Mathlib
import CycA
import CycF
import U12L22_Setup
import U12L22_Det
import U12L22_Ring
import U12L22_Mod
import U12L22_Gen
import U12L22_Free
import U12L22_Prob
import U12L22_Inv

/-!
# Lemma 22 (generators modulo `q`)

Let `q ≥ 2`, let `M` be a module lattice of conductor `c` and rank `k` (a Euclidean lattice with an isometry `ζ`,
`Φ_c(ζ) = 0`, of `Z`-rank `k φ(c)`), `R = Z[X]/(Φ_c)`, `R_q = R/qR`, `n = φ(c)`, and let `b` be a `Z`-basis of `M`.
Let `g = (g_1, ..., g_k) ∈ M^k` have coordinates `x_{il} ∈ {0, ..., q-1}` in the basis `b`, independent and uniform.

(a) `M/qM` is a free `R_q`-module of rank `k`. The determinant of the `nk × nk` matrix of the coordinates of the
vectors `ζ^j g_i`, `0 ≤ j < n`, `1 ≤ i ≤ k`, is prime to `q` exactly when the `g_i` generate `M/qM`, which has the
probability that a uniform matrix in `R_q^{k×k}` is invertible, and so at least `bound` if the proportion of
invertible matrices in `R_q^{k×k}` is at least `bound` (Lemma 13(b)).

(b) If the determinant is prime to `q`, then `(c_i) ↦ ∑ c_i g_i` is an isomorphism of `R`-modules from
`(q^{-1}R/R)^k` to `q^{-1}M/M`, with `q^{-1}R/R ⊂ (R ⊗ Q)/R` and `q^{-1}M/M ⊂ (M ⊗ Q)/M`.
-/

open Polynomial Finset

namespace U12L22

noncomputable section

variable {L : CycA.EucLat} {c k : ℕ} [NeZero c]

open Classical in
/-- **Lemma 22.** -/
theorem lemma22 (q : ℕ) [NeZero q] (hq : 2 ≤ q) (M : CycA.ModLat L c k)
    (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ) :
    -- (a) `M/qM` is free of rank `k` over `R_q`
    Nonempty (MQ M q ≃ₗ[Rq c q] (Fin k → Rq c q)) ∧
    -- the determinant is prime to `q` iff the `g_i` generate `M/qM`
    (∀ g : Fin k → L.Λ, IsCoprime (Dmat M b g).det (q : ℤ) ↔
      CycF.Generates (A := Rq c q) (fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q))) ∧
    -- such `g` exist
    (∃ g : Fin k → L.Λ, IsCoprime (Dmat M b g).det (q : ℤ)) ∧
    -- the proportion of good `g` is the proportion of invertible matrices of `R_q^{k×k}`
    ((univ.filter fun x : Fin k → (Fin k × Fin (Nat.totient c)) → Fin q =>
        IsCoprime (Dmat M b (gOf b q x)).det (q : ℤ)).card * (Fintype.card (Rq c q)) ^ (k * k) =
      (univ.filter fun G : Matrix (Fin k) (Fin k) (Rq c q) => IsUnit G.det).card *
        q ^ (k * (k * Nat.totient c))) ∧
    -- and it is at least `bound` when the proportion of invertible matrices is (Lemma 13(b))
    (∀ bound : ℝ, CycF.Lemma13b (Rq c q) k bound →
      bound ≤ ((univ.filter fun x : Fin k → (Fin k × Fin (Nat.totient c)) → Fin q =>
        IsCoprime (Dmat M b (gOf b q x)).det (q : ℤ)).card : ℝ) /
          (q : ℝ) ^ (k * (k * Nat.totient c))) ∧
    -- (b) the isomorphism `(q^{-1}R/R)^k ≅ q^{-1}M/M`
    (∀ g : Fin k → L.Λ, IsCoprime (Dmat M b g).det (q : ℤ) →
      Function.Bijective (Psi M q (fun i => toR M (g i)))) := by
  refine ⟨freeMQ M q b, ?_, ?_, lemma22a_eq_det M b q, fun bound h13 =>
    lemma22a_prob_det M b q bound h13, fun g hg => lemma22b M b q g hg⟩
  · intro g
    rw [isCoprime_det_iff_span, ← span_Rq_eq_top_iff]
    rfl
  · obtain ⟨g, hg⟩ := exists_gen M q (NeZero.ne q)
    exact ⟨g, (isCoprime_det_iff_span M b q g).2 hg⟩

end

end U12L22
