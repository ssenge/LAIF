import Mathlib
import U01C3_Path
import U01C3_Prob

/-!
# The algebraic sieve for `k`-paths

Soundness: without a `k`-path the polynomial of every run vanishes. Completeness: if the path
has `k1` vertices in `V1` and `l2` steps inside `V2`, the polynomial is nonzero of total degree
at most `k - 1 + k1 + l2`, so a random point of a finite field with at least twice as many
elements is a non-root with probability at least one half.
-/

open Finset

namespace U01C3

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- `G` has a path with `k` distinct vertices. -/
def HasKPath (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w : Fin k → V, Function.Injective w ∧ ∀ i ∈ Steps k, G.Adj (w i) (w (nx i))

theorem hasKPath_of_adm {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ}
    (h : AdmPath G s V1 k k1 l2) : HasKPath G k := by
  obtain ⟨w, hw, hW, -, -⟩ := h
  exact ⟨w, hw, hW.2⟩

/-- Soundness: if `G` has no `k`-path, the polynomial of every run is zero. -/
theorem sieve_sound (F : Type*) [Field F] [CharP F 2] (G : SimpleGraph V) (hno : ¬ HasKPath G k)
    (s : V) (V1 : Finset V) (k1 l2 : ℕ) : Rpoly F G s V1 k k1 l2 = 0 :=
  Rpoly_eq_zero F G s V1 k k1 l2 (fun h => hno (hasKPath_of_adm h))

theorem totalDegree_le_of_rename {n : ℕ} {ι : Fin n → Var V} (hι : Function.Injective ι)
    (F : Type*) [Field F] (q : MvPolynomial (Fin n) F) {R : MvPolynomial (Var V) F}
    (hR : R = MvPolynomial.rename ι q) : q.totalDegree ≤ R.totalDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [MvPolynomial.eq_C_of_isEmpty q]
    simp
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨g, hg⟩ := hι.hasLeftInverse
    have hq : q = MvPolynomial.rename g R := by
      rw [hR, MvPolynomial.rename_rename]
      have : g ∘ ι = id := funext hg
      rw [this, MvPolynomial.rename_id]; rfl
    calc q.totalDegree = (MvPolynomial.rename g R).totalDegree := congrArg _ hq
      _ ≤ R.totalDegree := MvPolynomial.totalDegree_rename_le _ _

/-- Completeness: if there is an admissible path, then in the finitely many variables occurring
in the polynomial, a uniformly random point of a finite field `F` with at least `2d` elements
is a non-root with probability at least one half. -/
theorem sieve_complete (F : Type*) [Field F] [Fintype F] [CharP F 2] (G : SimpleGraph V) (s : V)
    (V1 : Finset V) (k1 l2 : ℕ) (h : AdmPath G s V1 k k1 l2)
    (hF : 2 * (k - 1 + k1 + l2) ≤ Fintype.card F) :
    ∃ (n : ℕ) (ι : Fin n → Var V) (q : MvPolynomial (Fin n) F),
      Function.Injective ι ∧ Rpoly F G s V1 k k1 l2 = MvPolynomial.rename ι q ∧ q ≠ 0 ∧
      ((((Fintype.piFinset fun _ : Fin n => (univ : Finset F)).filter
          (fun b => MvPolynomial.eval b q = 0)).card : ℚ) ≤ (1 / 2) * (Fintype.card F : ℚ) ^ n) := by
  obtain ⟨n, ι, hι, q, hq⟩ := MvPolynomial.exists_fin_rename (Rpoly F G s V1 k k1 l2)
  have hne : Rpoly F G s V1 k k1 l2 ≠ 0 := Rpoly_ne_zero F G s V1 k k1 l2 h
  have hq0 : q ≠ 0 := by
    rintro rfl; apply hne; rw [hq]; simp
  have hdeg := (totalDegree_le_of_rename hι F q hq).trans (totalDegree_Rpoly_le F G s V1 k k1 l2)
  refine ⟨n, ι, q, hι, hq, hq0, ?_⟩
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hq0 (univ : Finset F)
  have hcard : (0 : ℚ≥0) < ((univ : Finset F).card : ℚ≥0) := by
    simp only [Finset.card_univ]; exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℚ≥0) < ((univ : Finset F).card : ℚ≥0) ^ n := by positivity
  rw [div_le_iff₀ hpow] at hsz
  have hdq : (q.totalDegree : ℚ≥0) / ((univ : Finset F).card : ℚ≥0) ≤ 1 / 2 := by
    rw [div_le_iff₀ hcard]
    have : 2 * q.totalDegree ≤ Fintype.card F := by omega
    have h2 : (2 : ℚ≥0) * q.totalDegree ≤ Fintype.card F := by exact_mod_cast this
    simp only [Finset.card_univ]
    calc (q.totalDegree : ℚ≥0) = (1 / 2) * (2 * q.totalDegree) := by ring
      _ ≤ (1 / 2) * (Fintype.card F) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have := hsz.trans (mul_le_mul_of_nonneg_right hdq (le_of_lt hpow))
  simp only [Finset.card_univ] at this
  exact_mod_cast this

end U01C3
