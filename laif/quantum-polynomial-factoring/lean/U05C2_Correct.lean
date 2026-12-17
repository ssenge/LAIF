import Mathlib
import PolyFactorFix
import U05C2_Algebra

/-!
# Correctness of the composition

* `IsDDF`: a list of pairs `(w_j, e_j)` is a distinct-degree factorization of `w`.
* `ddf_of_tests`, `tests_of_ddf`: the three tests characterize a distinct-degree factorization.
* `ddf_append`: distinct-degree factorizations of coprime parts combine.
* `piece_correct`: for a monic squarefree `f`, the small part `g` and the rest `h` satisfy `f = g h` with `g`, `h`
  coprime, `g` containing every irreducible factor of degree at most `t`, `h` having only irreducible factors of
  degree greater than `t`, and any distinct-degree factorizations of `g` and `h` combine to one of `f`.
* `leaf_degrees_dvd`: the irreducible factors of a polynomial dividing `X ^ (q ^ s) - X ^ (q ^ s')` have degrees
  dividing `s - s'`.
-/

namespace U05C2
open Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `L` is a distinct-degree factorization of `w`: the product of the parts is `w`, each part is monic and
all its irreducible factors have the degree recorded with it. -/
def IsDDF (w : K[X]) (L : List (K[X] × ℕ)) : Prop :=
  (L.map Prod.fst).prod = w ∧
    ∀ p ∈ L, p.1.Monic ∧ 1 ≤ p.2 ∧ ∀ π : K[X], Irreducible π → π ∣ p.1 → π.natDegree = p.2

theorem ddf_append {g r : K[X]} {Lg Lr : List (K[X] × ℕ)} (hg : IsDDF g Lg) (hr : IsDDF r Lr) :
    IsDDF (g * r) (Lg ++ Lr) := by
  refine ⟨by rw [List.map_append, List.prod_append, hg.1, hr.1], fun p hp => ?_⟩
  rcases List.mem_append.1 hp with h | h
  · exact hg.2 p h
  · exact hr.2 p h

/-- If all pairs pass the tests, the list is a distinct-degree factorization. -/
theorem ddf_of_tests {w : K[X]} {L : List (K[X] × ℕ)} (hprod : (L.map Prod.fst).prod = w)
    (h : ∀ p ∈ L, p.1.Monic ∧ 1 ≤ p.2 ∧ DdfPairTests p.1 p.2) : IsDDF w L :=
  ⟨hprod, fun p hp => ⟨(h p hp).1, (h p hp).2.1, fun π hπ hπp =>
    ddf_check_sound (h p hp).2.1 (h p hp).2.2 hπ hπp⟩⟩

/-- A distinct-degree factorization of a squarefree polynomial passes the tests. -/
theorem tests_of_ddf {w : K[X]} (hsq : Squarefree w) {L : List (K[X] × ℕ)} (h : IsDDF w L) :
    ∀ p ∈ L, DdfPairTests p.1 p.2 := by
  intro p hp
  have hdvd : p.1 ∣ w := by rw [← h.1]; exact List.dvd_prod (List.mem_map_of_mem hp)
  exact ddf_check_complete (h.2 p hp).2.1 (h.2 p hp).1 (hsq.squarefree_of_dvd hdvd) (h.2 p hp).2.2

/-- Irreducible factors of a divisor of `X ^ (q ^ s) - X ^ (q ^ s')` have degrees dividing `s - s'`. -/
theorem leaf_degrees_dvd {h : K[X]} {s s' : ℕ}
    (hh : h ∣ (X ^ (Fintype.card K ^ s) - X ^ (Fintype.card K ^ s') : K[X])) {π : K[X]}
    (hπ : Irreducible π) (hπh : π ∣ h) : (π.natDegree : ℤ) ∣ (s : ℤ) - (s' : ℤ) :=
  (frob_diff_dvd_iff hπ s s').1 (hπh.trans hh)

/-- Composition of the small and large parts for a squarefree monic `f`. -/
theorem piece_correct (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) {n t : ℕ} (ht : 0 < t)
    (hdeg : f.natDegree ≤ n) (S T : Finset ℕ)
    (hcov : PolyFactor.DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ)))) :
    ∃ g h : K[X], f = g * h ∧ g.Monic ∧ h.Monic ∧ IsCoprime g h ∧
      (∀ p : K[X], Irreducible p → p ∣ f → p.natDegree ≤ t → p ∣ g) ∧
      (∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
      (∀ Lg Lh : List (K[X] × ℕ), IsDDF g Lg → IsDDF h Lh → IsDDF f (Lg ++ Lh)) := by
  obtain ⟨h, hfh, hhm, hhsq, hbig, -, -⟩ := PolyFactor.reduction_correct f hf hsq ht hdeg S T hcov
  set g := PolyFactor.smallPart f S T with hg
  have hgm : g.Monic := PolyFactor.smallPart_monic f hf S T
  refine ⟨g, h, hfh, hgm, hhm, coprime_of_squarefree_mul (hfh ▸ hsq), ?_, hbig, ?_⟩
  · intro p hp hpf hpt
    exact PolyFactor.small_factor_in_smallPart f t S T hcov p hp hpf hpt
  · intro Lg Lh h1 h2
    rw [hfh]
    exact ddf_append h1 h2

end U05C2
