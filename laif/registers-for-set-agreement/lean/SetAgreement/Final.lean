import SetAgreement.LemmaU
import SetAgreement.Main

/-!
# Two components are not enough for set agreement among `n ≥ k + 1 + ⌈k/2⌉` processes
-/

namespace SetAgreement

universe u v w

variable {n k : ℕ} {I : Type u} {V : Type v}

/-- Lemma U holds for every obstruction-free protocol. -/
theorem lemmaU_holds {P : Protocol.{u, v, w} n I V} (hOF : ObstructionFree P) : LemmaU P :=
  fun x s₀ _ _ _ hpq hpt hqt h => lemmaU hOF x s₀ hpq hpt hqt h

/-- With pairwise different inputs, some execution has at least `⌊(2n + 1)/3⌋` different outputs. -/
theorem outputs {P : Protocol.{u, v, w} n I V} (hOF : ObstructionFree P) (hV : Valid P) (hn : 0 < n)
    (x : Fin n → I) (hx : Function.Injective x) :
    ∃ (s : List (Fin n)) (A : Finset I), (∀ y ∈ A, ∃ p, (run (start P x) s).loc p = .done y) ∧
      (2 * n + 1) / 3 ≤ A.card :=
  many_outputs (lemmaU_holds hOF) hOF hV hn x hx

/-- Theorem 1: for `n ≥ k + 1 + ⌈k/2⌉` and at least `n` input values, no deterministic protocol on two
components is obstruction-free, valid and `k`-agreeing. Processes may have identifiers. -/
theorem theorem1 (hn : k + 1 + (k + 1) / 2 ≤ n) (e : Fin n ↪ I) :
    ¬ ∃ P : Protocol.{u, v, w} n I V, ObstructionFree P ∧ Valid P ∧ KAgree P k :=
  fun ⟨_, hOF, hV, hk⟩ => not_kAgree (lemmaU_holds hOF) hOF hV hn e hk

/-- The smallest case: two components do not solve 2-set agreement among four processes. -/
theorem four_processes (e : Fin 4 ↪ I) :
    ¬ ∃ P : Protocol.{u, v, w} 4 I V, ObstructionFree P ∧ Valid P ∧ KAgree P 2 :=
  theorem1 (by norm_num) e

/-- The three conditions can hold together when `n ≤ k`. -/
theorem all_conditions (n : ℕ) (I : Type u) (V : Type v) :
    ∃ P : Protocol.{u, v, u} n I V, ObstructionFree P ∧ Valid P ∧ KAgree P n := by
  classical
  obtain ⟨P, hOF, hV⟩ := echo_ok n I V
  refine ⟨P, hOF, hV, fun x s A hA => ?_⟩
  have hsub : A ⊆ Finset.univ.image x := fun y hy => by
    obtain ⟨p, hp⟩ := hA y hy
    obtain ⟨q, hq⟩ := hV x s p y hp
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩
  calc A.card ≤ (Finset.univ.image x).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

end SetAgreement
