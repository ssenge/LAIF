import Mathlib
import Targets.QModel
import Targets.Hyp
import Units.T12_Circ
import U03M2_Main
import U03W3_Group
import U03W3_Norm
import U03W3_Cls

/-!
# The classical tail of the search circuit

The qubits of the circuit are the disjoint union of the solver qubits, the qubits of the preparation circuit, a copy of the
ratio register, six normalised generator registers, a zero register, seven label registers, a flag qubit and two pools of
clean ancillas. The tail of the circuit copies the ratio, normalises the six generators, queries the oracle at the
encoding of the identity and at the six normalised generators, and sets the flag when some generator is accepted
with the label of the identity.
-/

namespace U03W3
open Targets UnitriHSP U03M3 U03M2
open scoped Classical

/-- The disjoint union of the blocks of qubits. -/
abbrev QT (p : ℕ) [Fact p.Prime] (l nC nP P1 P2 : ℕ) : Type :=
  Fin nC ⊕ (Fin nP ⊕ (Fin (wid p) ⊕ ((Fin 6 × Fin (6 * wid p)) ⊕ (Fin (6 * wid p) ⊕
    ((Fin 7 × Fin l) ⊕ (Unit ⊕ (Fin P1 ⊕ Fin P2)))))))

section Pos
variable {p : ℕ} [Fact p.Prime] {l nC nP P1 P2 nS : ℕ} (e : QT p l nC nP P1 P2 ≃ Fin nS)

def pC (a : Fin nC) : Fin nS := e (Sum.inl a)
def pP (a : Fin nP) : Fin nS := e (Sum.inr (Sum.inl a))
def pK (a : Fin (wid p)) : Fin nS := e (Sum.inr (Sum.inr (Sum.inl a)))
def pN (a : Fin 6 × Fin (6 * wid p)) : Fin nS := e (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
def pZ (a : Fin (6 * wid p)) : Fin nS := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
def pY (a : Fin 7 × Fin l) : Fin nS := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))))
def pF : Fin nS := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
def pQ1 (a : Fin P1) : Fin nS :=
  e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))))))
def pQ2 (a : Fin P2) : Fin nS :=
  e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))))

theorem pC_inj : Function.Injective (pC e) := fun a b h => Sum.inl_injective (e.injective h)
theorem pP_inj : Function.Injective (pP e) := fun a b h => Sum.inl_injective (Sum.inr_injective (e.injective h))
theorem pK_inj : Function.Injective (pK e) := fun a b h => by
  have := e.injective h; simpa using this
theorem pN_inj : Function.Injective (pN e) := fun a b h => by
  have := e.injective h; simpa using this
theorem pZ_inj : Function.Injective (pZ e) := fun a b h => by
  have := e.injective h; simpa using this
theorem pY_inj : Function.Injective (pY e) := fun a b h => by
  have := e.injective h; simpa using this
theorem pQ1_inj : Function.Injective (pQ1 e) := fun a b h => by
  have := e.injective h; simpa using this
theorem pQ2_inj : Function.Injective (pQ2 e) := fun a b h => by
  have := e.injective h; simpa using this

end Pos


section Queries
variable {n m l : ℕ}

/-- A list of queries whose outputs are disjoint and avoid all inputs xors the oracle values. -/
theorem effs_queries (O : Bits m → Bits l) :
    ∀ (ps : List ((Fin m → Fin n) × (Fin l → Fin n))) (b : Bits n),
      (∀ pr ∈ ps, ∀ pr' ∈ ps, ∀ a j, pr.1 a ≠ pr'.2 j) →
      ps.Pairwise (fun pr pr' => ∀ j j', pr.2 j ≠ pr'.2 j') →
      effs O (ps.map (fun pr => (Instr.query pr.1 pr.2 : Instr n m l))) b =
        fun q => xor (b q) (decide (∃ pr ∈ ps, ∃ j, pr.2 j = q ∧ O (fun a => b (pr.1 a)) j = true))
  | [], b, _, _ => by
      funext q; simp [effs]
  | pr :: ps, b, hd, hp => by
      have hd' : ∀ pr' ∈ ps, ∀ pr'' ∈ ps, ∀ a j, pr'.1 a ≠ pr''.2 j :=
        fun x hx y hy => hd x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      have hp' := (List.pairwise_cons.mp hp)
      set v := O (fun a => b (pr.1 a)) with hv
      have h1 : effs O ((pr :: ps).map (fun pr => (Instr.query pr.1 pr.2 : Instr n m l))) b =
          effs O (ps.map (fun pr => (Instr.query pr.1 pr.2 : Instr n m l))) (xorInto pr.2 v b) := rfl
      rw [h1, effs_queries O ps _ hd' hp'.2]
      funext q
      have hO : ∀ pr' ∈ ps, (fun a => xorInto pr.2 v b (pr'.1 a)) = fun a => b (pr'.1 a) := by
        intro pr' hpr'
        funext a
        exact xorInto_of_not _ _ _ _ (fun j => (hd pr' (List.mem_cons_of_mem _ hpr') pr (List.mem_cons_self) a j).symm)
      have hq : (∃ pr' ∈ ps, ∃ j, pr'.2 j = q ∧ O (fun a => xorInto pr.2 v b (pr'.1 a)) j = true) ↔
          (∃ pr' ∈ ps, ∃ j, pr'.2 j = q ∧ O (fun a => b (pr'.1 a)) j = true) := by
        constructor
        · rintro ⟨pr', h1, j, h2, h3⟩; exact ⟨pr', h1, j, h2, by rwa [hO pr' h1] at h3⟩
        · rintro ⟨pr', h1, j, h2, h3⟩; exact ⟨pr', h1, j, h2, by rwa [hO pr' h1]⟩
      simp only [hq]
      have hx : xorInto pr.2 v b q = xor (b q) (decide (∃ j, pr.2 j = q ∧ v j = true)) := rfl
      rw [hx]
      by_cases hA : ∃ j, pr.2 j = q ∧ v j = true
      · have hB : ¬ ∃ pr' ∈ ps, ∃ j, pr'.2 j = q ∧ O (fun a => b (pr'.1 a)) j = true := by
          rintro ⟨pr', h1, j', h2, -⟩
          obtain ⟨j, h3, -⟩ := hA
          exact hp'.1 pr' h1 j j' (h3.trans h2.symm)
        have hC : ∃ pr' ∈ pr :: ps, ∃ j, pr'.2 j = q ∧ O (fun a => b (pr'.1 a)) j = true := by
          obtain ⟨j, h3, h4⟩ := hA
          exact ⟨pr, List.mem_cons_self, j, h3, h4⟩
        simp only [hA, hB, hC, decide_true, decide_false, Bool.xor_false]
      · by_cases hB : ∃ pr' ∈ ps, ∃ j, pr'.2 j = q ∧ O (fun a => b (pr'.1 a)) j = true
        · have hC : ∃ pr' ∈ pr :: ps, ∃ j, pr'.2 j = q ∧ O (fun a => b (pr'.1 a)) j = true := by
            obtain ⟨pr', h1, j, h3, h4⟩ := hB
            exact ⟨pr', List.mem_cons_of_mem _ h1, j, h3, h4⟩
          simp only [hA, hB, hC, decide_true, decide_false, Bool.xor_false]
        · have hC : ¬ ∃ pr' ∈ pr :: ps, ∃ j, pr'.2 j = q ∧ O (fun a => b (pr'.1 a)) j = true := by
            rintro ⟨pr', h1, j, h3, h4⟩
            rcases List.mem_cons.mp h1 with rfl | h1
            · exact hA ⟨j, h3, h4⟩
            · exact hB ⟨pr', h1, j, h3, h4⟩
          simp only [hA, hB, hC, decide_false, Bool.xor_false]

end Queries


section Tens
variable {n N : ℕ}

/-- The basis state that is `cC` on the range of `e` and `c0` outside. -/
noncomputable def joinE (e : Fin n → Fin N) (c0 : Bits N) (cC : Bits n) : Bits N :=
  fun q => if h : ∃ a, e a = q then cC h.choose else c0 q

theorem joinE_comp (e : Fin n → Fin N) (he : Function.Injective e) (c0 : Bits N) (cC : Bits n) (a : Fin n) :
    joinE e c0 cC (e a) = cC a := by
  have h : ∃ a', e a' = e a := ⟨a, rfl⟩
  simp only [joinE, dif_pos h]
  rw [he h.choose_spec]

theorem joinE_out (e : Fin n → Fin N) (c0 : Bits N) (cC : Bits n) (q : Fin N) (hq : ∀ a, e a ≠ q) :
    joinE e c0 cC q = c0 q := by
  have h : ¬ ∃ a, e a = q := fun ⟨a, ha⟩ => hq a ha
  simp only [joinE, dif_neg h]

theorem joinE_inj (e : Fin n → Fin N) (he : Function.Injective e) (c0 : Bits N) :
    Function.Injective (joinE e c0) := by
  intro c d h
  funext a
  rw [← joinE_comp e he c0 c a, h, joinE_comp e he c0 d a]

theorem tens_joinE (e : Fin n → Fin N) (he : Function.Injective e) (c0 : Bits N) (ψ : Bits n → ℂ)
    (cC : Bits n) : tens e c0 ψ (joinE e c0 cC) = ψ cC := by
  unfold tens
  rw [if_pos]
  · congr 1; funext a; exact joinE_comp e he c0 cC a
  · intro q hq
    exact joinE_out e c0 cC q (fun a ha => hq ⟨a, ha⟩)

theorem tens_eq_join (e : Fin n → Fin N) (he : Function.Injective e) (c0 : Bits N) (ψ : Bits n → ℂ)
    (c : Bits N) (hc : ∀ q, q ∉ Set.range e → c q = c0 q) :
    c = joinE e c0 (fun a => c (e a)) := by
  funext q
  by_cases hq : ∃ a, e a = q
  · obtain ⟨a, rfl⟩ := hq
    rw [joinE_comp e he]
  · rw [joinE_out e c0 _ q (fun a ha => hq ⟨a, ha⟩)]
    exact hc q (fun ⟨a, ha⟩ => hq ⟨a, ha⟩)

theorem sum_tens (e : Fin n → Fin N) (he : Function.Injective e) (c0 : Bits N) (ψ : Bits n → ℂ)
    (g : Bits N → ℝ) :
    ∑ c : Bits N, ‖tens e c0 ψ c‖ ^ 2 * g c = ∑ cC : Bits n, ‖ψ cC‖ ^ 2 * g (joinE e c0 cC) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (joinE e c0)))]
  · rw [Finset.sum_image (fun x _ y _ h => joinE_inj e he c0 h)]
    refine Finset.sum_congr rfl fun cC _ => ?_
    rw [tens_joinE e he]
  · intro c _ hc
    have : tens e c0 ψ c = 0 := by
      unfold tens
      rw [if_neg]
      intro hcond
      exact hc (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (tens_eq_join e he c0 ψ c hcond).symm⟩)
    simp [this]

end Tens


section Cnots
variable {n m l : ℕ}

/-- A list of CNOT gates with disjoint targets that avoid all controls. -/
theorem effs_cnots (O : Bits m → Bits l) :
    ∀ (ps : List (Fin n × Fin n)) (b : Bits n),
      (∀ pr ∈ ps, ∀ pr' ∈ ps, pr.1 ≠ pr'.2) →
      ps.Pairwise (fun pr pr' => pr.2 ≠ pr'.2) →
      effs O (ps.map (fun pr => (Instr.cnot pr.1 pr.2 : Instr n m l))) b =
        fun q => xor (b q) (decide (∃ pr ∈ ps, pr.2 = q ∧ b pr.1 = true))
  | [], b, _, _ => by
      funext q; simp [effs]
  | pr :: ps, b, hd, hp => by
      have hd' : ∀ pr' ∈ ps, ∀ pr'' ∈ ps, pr'.1 ≠ pr''.2 :=
        fun x hx y hy => hd x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      have hp' := (List.pairwise_cons.mp hp)
      have h1 : effs O ((pr :: ps).map (fun pr => (Instr.cnot pr.1 pr.2 : Instr n m l))) b =
          effs O (ps.map (fun pr => (Instr.cnot pr.1 pr.2 : Instr n m l)))
            (Function.update b pr.2 (xor (b pr.2) (b pr.1))) := rfl
      rw [h1, effs_cnots O ps _ hd' hp'.2]
      funext q
      have hO : ∀ pr' ∈ ps, Function.update b pr.2 (xor (b pr.2) (b pr.1)) pr'.1 = b pr'.1 := by
        intro pr' hpr'
        exact Function.update_of_ne (hd pr' (List.mem_cons_of_mem _ hpr') pr List.mem_cons_self) _ _
      have hq : (∃ pr' ∈ ps, pr'.2 = q ∧ Function.update b pr.2 (xor (b pr.2) (b pr.1)) pr'.1 = true) ↔
          (∃ pr' ∈ ps, pr'.2 = q ∧ b pr'.1 = true) := by
        constructor
        · rintro ⟨pr', h1, h2, h3⟩; exact ⟨pr', h1, h2, by rwa [hO pr' h1] at h3⟩
        · rintro ⟨pr', h1, h2, h3⟩; exact ⟨pr', h1, h2, by rwa [hO pr' h1]⟩
      simp only [hq]
      by_cases hqe : q = pr.2
      · subst hqe
        have hB : ¬ ∃ pr' ∈ ps, pr'.2 = pr.2 ∧ b pr'.1 = true := by
          rintro ⟨pr', h1, h2, -⟩
          exact hp'.1 pr' h1 h2.symm
        have hC : (∃ pr' ∈ pr :: ps, pr'.2 = pr.2 ∧ b pr'.1 = true) ↔ b pr.1 = true := by
          constructor
          · rintro ⟨pr', h1, h2, h3⟩
            rcases List.mem_cons.mp h1 with rfl | h1
            · exact h3
            · exact absurd ⟨pr', h1, h2, h3⟩ hB
          · intro h; exact ⟨pr, List.mem_cons_self, rfl, h⟩
        simp only [Function.update_self, hB, hC, decide_false, Bool.xor_false]
        cases b pr.2 <;> cases b pr.1 <;> simp
      · have hC : (∃ pr' ∈ pr :: ps, pr'.2 = q ∧ b pr'.1 = true) ↔ (∃ pr' ∈ ps, pr'.2 = q ∧ b pr'.1 = true) := by
          constructor
          · rintro ⟨pr', h1, h2, h3⟩
            rcases List.mem_cons.mp h1 with rfl | h1
            · exact absurd h2.symm hqe
            · exact ⟨pr', h1, h2, h3⟩
          · rintro ⟨pr', h1, h2, h3⟩; exact ⟨pr', List.mem_cons_of_mem _ h1, h2, h3⟩
        simp only [Function.update_of_ne hqe, hC]

end Cnots


section Disj
variable {p : ℕ} [Fact p.Prime] {l nC nP P1 P2 nS : ℕ} (e : QT p l nC nP P1 P2 ≃ Fin nS)

/-- Which block of qubits an element belongs to. -/
def tg : QT p l nC nP P1 P2 → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 4
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 5
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => 6
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) => 7
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))))) => 8

theorem pdisj (x y : QT p l nC nP P1 P2) (h : tg x ≠ tg y) : e x ≠ e y := fun hh => h (by rw [e.injective hh])

theorem pC_ne_pP (a : Fin nC) (b : Fin nP) : pC e a ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pC, pP])
theorem pC_ne_pK (a : Fin nC) (b : Fin (wid p)) : pC e a ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pC, pK])
theorem pC_ne_pN (a : Fin nC) (b : Fin 6 × Fin (6 * wid p)) : pC e a ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pC, pN])
theorem pC_ne_pZ (a : Fin nC) (b : Fin (6 * wid p)) : pC e a ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pC, pZ])
theorem pC_ne_pY (a : Fin nC) (b : Fin 7 × Fin l) : pC e a ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pC, pY])
theorem pC_ne_pF (a : Fin nC) : pC e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pC, pF])
theorem pC_ne_pQ1 (a : Fin nC) (b : Fin P1) : pC e a ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pC, pQ1])
theorem pC_ne_pQ2 (a : Fin nC) (b : Fin P2) : pC e a ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pC, pQ2])
theorem pP_ne_pC (a : Fin nP) (b : Fin nC) : pP e a ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pP, pC])
theorem pP_ne_pK (a : Fin nP) (b : Fin (wid p)) : pP e a ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pP, pK])
theorem pP_ne_pN (a : Fin nP) (b : Fin 6 × Fin (6 * wid p)) : pP e a ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pP, pN])
theorem pP_ne_pZ (a : Fin nP) (b : Fin (6 * wid p)) : pP e a ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pP, pZ])
theorem pP_ne_pY (a : Fin nP) (b : Fin 7 × Fin l) : pP e a ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pP, pY])
theorem pP_ne_pF (a : Fin nP) : pP e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pP, pF])
theorem pP_ne_pQ1 (a : Fin nP) (b : Fin P1) : pP e a ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pP, pQ1])
theorem pP_ne_pQ2 (a : Fin nP) (b : Fin P2) : pP e a ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pP, pQ2])
theorem pK_ne_pC (a : Fin (wid p)) (b : Fin nC) : pK e a ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pK, pC])
theorem pK_ne_pP (a : Fin (wid p)) (b : Fin nP) : pK e a ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pK, pP])
theorem pK_ne_pN (a : Fin (wid p)) (b : Fin 6 × Fin (6 * wid p)) : pK e a ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pK, pN])
theorem pK_ne_pZ (a : Fin (wid p)) (b : Fin (6 * wid p)) : pK e a ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pK, pZ])
theorem pK_ne_pY (a : Fin (wid p)) (b : Fin 7 × Fin l) : pK e a ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pK, pY])
theorem pK_ne_pF (a : Fin (wid p)) : pK e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pK, pF])
theorem pK_ne_pQ1 (a : Fin (wid p)) (b : Fin P1) : pK e a ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pK, pQ1])
theorem pK_ne_pQ2 (a : Fin (wid p)) (b : Fin P2) : pK e a ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pK, pQ2])
theorem pN_ne_pC (a : Fin 6 × Fin (6 * wid p)) (b : Fin nC) : pN e a ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pN, pC])
theorem pN_ne_pP (a : Fin 6 × Fin (6 * wid p)) (b : Fin nP) : pN e a ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pN, pP])
theorem pN_ne_pK (a : Fin 6 × Fin (6 * wid p)) (b : Fin (wid p)) : pN e a ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pN, pK])
theorem pN_ne_pZ (a : Fin 6 × Fin (6 * wid p)) (b : Fin (6 * wid p)) : pN e a ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pN, pZ])
theorem pN_ne_pY (a : Fin 6 × Fin (6 * wid p)) (b : Fin 7 × Fin l) : pN e a ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pN, pY])
theorem pN_ne_pF (a : Fin 6 × Fin (6 * wid p)) : pN e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pN, pF])
theorem pN_ne_pQ1 (a : Fin 6 × Fin (6 * wid p)) (b : Fin P1) : pN e a ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pN, pQ1])
theorem pN_ne_pQ2 (a : Fin 6 × Fin (6 * wid p)) (b : Fin P2) : pN e a ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pN, pQ2])
theorem pZ_ne_pC (a : Fin (6 * wid p)) (b : Fin nC) : pZ e a ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pZ, pC])
theorem pZ_ne_pP (a : Fin (6 * wid p)) (b : Fin nP) : pZ e a ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pZ, pP])
theorem pZ_ne_pK (a : Fin (6 * wid p)) (b : Fin (wid p)) : pZ e a ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pZ, pK])
theorem pZ_ne_pN (a : Fin (6 * wid p)) (b : Fin 6 × Fin (6 * wid p)) : pZ e a ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pZ, pN])
theorem pZ_ne_pY (a : Fin (6 * wid p)) (b : Fin 7 × Fin l) : pZ e a ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pZ, pY])
theorem pZ_ne_pF (a : Fin (6 * wid p)) : pZ e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pZ, pF])
theorem pZ_ne_pQ1 (a : Fin (6 * wid p)) (b : Fin P1) : pZ e a ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pZ, pQ1])
theorem pZ_ne_pQ2 (a : Fin (6 * wid p)) (b : Fin P2) : pZ e a ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pZ, pQ2])
theorem pY_ne_pC (a : Fin 7 × Fin l) (b : Fin nC) : pY e a ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pY, pC])
theorem pY_ne_pP (a : Fin 7 × Fin l) (b : Fin nP) : pY e a ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pY, pP])
theorem pY_ne_pK (a : Fin 7 × Fin l) (b : Fin (wid p)) : pY e a ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pY, pK])
theorem pY_ne_pN (a : Fin 7 × Fin l) (b : Fin 6 × Fin (6 * wid p)) : pY e a ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pY, pN])
theorem pY_ne_pZ (a : Fin 7 × Fin l) (b : Fin (6 * wid p)) : pY e a ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pY, pZ])
theorem pY_ne_pF (a : Fin 7 × Fin l) : pY e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pY, pF])
theorem pY_ne_pQ1 (a : Fin 7 × Fin l) (b : Fin P1) : pY e a ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pY, pQ1])
theorem pY_ne_pQ2 (a : Fin 7 × Fin l) (b : Fin P2) : pY e a ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pY, pQ2])
theorem pF_ne_pC (b : Fin nC) : pF e ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pF, pC])
theorem pF_ne_pP (b : Fin nP) : pF e ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pF, pP])
theorem pF_ne_pK (b : Fin (wid p)) : pF e ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pF, pK])
theorem pF_ne_pN (b : Fin 6 × Fin (6 * wid p)) : pF e ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pF, pN])
theorem pF_ne_pZ (b : Fin (6 * wid p)) : pF e ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pF, pZ])
theorem pF_ne_pY (b : Fin 7 × Fin l) : pF e ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pF, pY])
theorem pF_ne_pQ1 (b : Fin P1) : pF e ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pF, pQ1])
theorem pF_ne_pQ2 (b : Fin P2) : pF e ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pF, pQ2])
theorem pQ1_ne_pC (a : Fin P1) (b : Fin nC) : pQ1 e a ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pQ1, pC])
theorem pQ1_ne_pP (a : Fin P1) (b : Fin nP) : pQ1 e a ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pQ1, pP])
theorem pQ1_ne_pK (a : Fin P1) (b : Fin (wid p)) : pQ1 e a ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pQ1, pK])
theorem pQ1_ne_pN (a : Fin P1) (b : Fin 6 × Fin (6 * wid p)) : pQ1 e a ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pQ1, pN])
theorem pQ1_ne_pZ (a : Fin P1) (b : Fin (6 * wid p)) : pQ1 e a ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pQ1, pZ])
theorem pQ1_ne_pY (a : Fin P1) (b : Fin 7 × Fin l) : pQ1 e a ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pQ1, pY])
theorem pQ1_ne_pF (a : Fin P1) : pQ1 e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pQ1, pF])
theorem pQ1_ne_pQ2 (a : Fin P1) (b : Fin P2) : pQ1 e a ≠ pQ2 e b :=
  pdisj e _ _ (by simp [tg, pQ1, pQ2])
theorem pQ2_ne_pC (a : Fin P2) (b : Fin nC) : pQ2 e a ≠ pC e b :=
  pdisj e _ _ (by simp [tg, pQ2, pC])
theorem pQ2_ne_pP (a : Fin P2) (b : Fin nP) : pQ2 e a ≠ pP e b :=
  pdisj e _ _ (by simp [tg, pQ2, pP])
theorem pQ2_ne_pK (a : Fin P2) (b : Fin (wid p)) : pQ2 e a ≠ pK e b :=
  pdisj e _ _ (by simp [tg, pQ2, pK])
theorem pQ2_ne_pN (a : Fin P2) (b : Fin 6 × Fin (6 * wid p)) : pQ2 e a ≠ pN e b :=
  pdisj e _ _ (by simp [tg, pQ2, pN])
theorem pQ2_ne_pZ (a : Fin P2) (b : Fin (6 * wid p)) : pQ2 e a ≠ pZ e b :=
  pdisj e _ _ (by simp [tg, pQ2, pZ])
theorem pQ2_ne_pY (a : Fin P2) (b : Fin 7 × Fin l) : pQ2 e a ≠ pY e b :=
  pdisj e _ _ (by simp [tg, pQ2, pY])
theorem pQ2_ne_pF (a : Fin P2) : pQ2 e a ≠ pF e :=
  pdisj e _ _ (by simp [tg, pQ2, pF])
theorem pQ2_ne_pQ1 (a : Fin P2) (b : Fin P1) : pQ2 e a ≠ pQ1 e b :=
  pdisj e _ _ (by simp [tg, pQ2, pQ1])

end Disj


section Build
variable {p : ℕ} [Fact p.Prime] {l nC nP P1 P2 nS : ℕ} (e : QT p l nC nP P1 P2 ≃ Fin nS)

/-- The control register of the ratio: the register `reg` of the preparation block. -/
def ctlOf (reg : Fin (wid p) → Fin nP) : Fin (wid p) → Fin nS := fun j => pP e (reg j)

/-- The positions of the bits of the six generators in the solver block. -/
def tinGen (out : Fin (6 * (6 * wid p)) → Fin nC) : Fin 6 × Fin (6 * wid p) → Fin nS :=
  fun ij => pC e (out (finProdFinEquiv ij))

/-- The inputs of the flag circuit. -/
def tin2 (out : Fin (6 * (6 * wid p)) → Fin nC) : FIn p l → Fin nS :=
  Sum.elim (fun j => pK e j) (Sum.elim (tinGen e out) (fun kj => pY e kj))

/-- Copy the ratio register. -/
def cpyList (reg : Fin (wid p) → Fin nP) : List (Fin nS × Fin nS) :=
  List.ofFn (fun j : Fin (wid p) => (pP e (reg j), pK e j))

/-- The seven oracle queries. -/
def qList : List ((Fin (6 * wid p) → Fin nS) × (Fin l → Fin nS)) :=
  (fun a => pZ e a, fun j => pY e (0, j)) ::
    List.ofFn (fun i : Fin 6 => ((fun a => pN e (i, a)), (fun j => pY e (i.succ, j))))

/-- The tail of the circuit. -/
def tailC (reg : Fin (wid p) → Fin nP) (cs0 cs2 : List (CG nS)) : Circ nS (6 * wid p) l :=
  (cpyList e reg).map (fun pr => (Instr.cnot pr.1 pr.2 : Instr nS (6 * wid p) l)) ++
    (cs0.map CG.toI ++ ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr nS (6 * wid p) l)) ++
      cs2.map CG.toI))

/-- The circuit of the search stage before the substitution of the oracle. -/
def Sfull (C : Circ nC (6 * wid p) l) (reg : Fin (wid p) → Fin nP) (cs0 cs2 : List (CG nS)) :
    Circ nS (6 * wid p) l :=
  C.map (mapI (pC e)) ++ tailC e reg cs0 cs2

theorem qList_mem (pr) (h : pr ∈ qList (p := p) (l := l) e) :
    pr = (fun a => pZ e a, fun j => pY e (0, j)) ∨
      ∃ i : Fin 6, pr = ((fun a => pN e (i, a)), (fun j => pY e (i.succ, j))) := by
  unfold qList at h
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact Or.inr ⟨i, hi.symm⟩

theorem qList_in_ne (pr pr') (h : pr ∈ qList (p := p) (l := l) e) (h' : pr' ∈ qList (p := p) (l := l) e) (a j) :
    pr.1 a ≠ pr'.2 j := by
  rcases qList_mem e pr h with rfl | ⟨i, rfl⟩ <;> rcases qList_mem e pr' h' with rfl | ⟨i', rfl⟩
  · exact pZ_ne_pY e _ _
  · exact pZ_ne_pY e _ _
  · exact pN_ne_pY e _ _
  · exact pN_ne_pY e _ _

theorem qList_pairwise : (qList (p := p) (l := l) e).Pairwise (fun pr pr' => ∀ j j', pr.2 j ≠ pr'.2 j') := by
  unfold qList
  refine List.pairwise_cons.mpr ⟨?_, ?_⟩
  · intro pr' hpr' j j' hjj
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hpr'
    subst hi
    have := congrArg Prod.fst (pY_inj e hjj)
    exact Fin.succ_ne_zero i this.symm
  · rw [List.pairwise_ofFn]
    intro i i' hii' j j' hjj
    have := pY_inj e hjj
    have h1 := congrArg Prod.fst this
    exact absurd (Fin.succ_injective _ h1) (ne_of_lt hii')

end Build


section Frozen
variable {nC nS w m l : ℕ}

theorem frozen_mapI (f : Fin nC → Fin nS) (ctl : Fin w → Fin nS) (h : ∀ a j, f a ≠ ctl j)
    (i : Instr nC m l) : FrozenBy ctl (mapI f i) ∧ QAvoid ctl (mapI f i) := by
  cases i with
  | x j => exact ⟨fun k hk => h j k hk.symm, trivial⟩
  | h j => exact ⟨fun k hk => h j k hk.symm, trivial⟩
  | t j => exact ⟨fun k hk => h j k hk.symm, trivial⟩
  | cnot j k => exact ⟨fun q hq => h k q hq.symm, trivial⟩
  | ccx j k q => exact ⟨fun q' hq => h q q' hq.symm, trivial⟩
  | ry j θ => exact ⟨fun k hk => h j k hk.symm, trivial⟩
  | cry c j θ => exact ⟨fun k hk => h j k hk.symm, trivial⟩
  | query inp out =>
    exact ⟨fun q j hq => h (out j) q hq.symm, fun a j => h (inp a) j⟩

theorem frozen_toI (ctl : Fin w → Fin nS) (g : CG nS) (h : ∀ j, ctl j ≠ g.tgt) :
    FrozenBy ctl (g.toI : Instr nS m l) := by
  cases g with
  | x i => exact h
  | cnot i j => exact h
  | ccx i j k => exact h

end Frozen


section Spec
variable {p : ℕ} [Fact p.Prime] {l nC nP P1 P2 nS : ℕ} (e : QT p l nC nP P1 P2 ≃ Fin nS)

/-- The six parallel normalisers. -/
noncomputable def F0 (p : ℕ) [Fact p.Prime] : (Fin 6 × Fin (6 * wid p) → Bool) → (Fin 6 × Fin (6 * wid p) → Bool) :=
  fun v x => nrmF p (fun j => v (x.1, j)) x.2

/-- The properties of the two classical circuits placed in the tail. -/
structure TailSpec (out : Fin (6 * (6 * wid p)) → Fin nC) (known : U4 p) (cs0 cs2 : List (CG nS)) : Prop where
  wf0 : ∀ g ∈ cs0, g.WF
  in0 : ∀ g ∈ cs0, g.In (fun q => (∃ i, tinGen e out i = q) ∨ (∃ j, pN e j = q) ∨ ∃ k, pQ1 e k = q)
  sem0 : CS cs0 (tinGen e out) (pN e) (F0 p) (Set.range (pQ1 e))
  wf2 : ∀ g ∈ cs2, g.WF
  in2 : ∀ g ∈ cs2, g.In (fun q => (∃ i, tin2 e out i = q) ∨ (∃ _ : Unit, pF e = q) ∨ ∃ k, pQ2 e k = q)
  sem2 : CS cs2 (tin2 (l := l) e out) (fun _ : Unit => pF e) (flagF known) (Set.range (pQ2 e))

variable {e} {out : Fin (6 * (6 * wid p)) → Fin nC} {known : U4 p} {cs0 cs2 : List (CG nS)}
  (hT : TailSpec e out known cs0 cs2) (reg : Fin (wid p) → Fin nP)

include hT in
theorem tail_permwf : ∀ i ∈ tailC e reg cs0 cs2, i.IsPerm ∧ i.WF := by
  intro i hi
  unfold tailC at hi
  simp only [List.mem_append, List.mem_map] at hi
  rcases hi with ⟨pr, hpr, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨pr, hpr, rfl⟩ | ⟨g, hg, rfl⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpr
    exact ⟨trivial, pP_ne_pK e _ _⟩
  · exact effC_wf_perm cs0 hT.wf0 _ (List.mem_map_of_mem hg)
  · refine ⟨trivial, ?_, ?_, ?_⟩
    · rcases qList_mem e pr hpr with rfl | ⟨i, rfl⟩
      · exact pZ_inj e
      · intro a b hab; exact Prod.ext_iff.mp (pN_inj e hab) |>.2
    · rcases qList_mem e pr hpr with rfl | ⟨i, rfl⟩
      · intro a b hab; simpa using pY_inj e hab
      · intro a b hab
        have := pY_inj e hab
        simpa using this
    · exact fun a j => qList_in_ne e pr pr hpr hpr a j
  · exact effC_wf_perm cs2 hT.wf2 _ (List.mem_map_of_mem hg)


theorem qavoid_toI (ctl : Fin (wid p) → Fin nS) (g : CG nS) :
    QAvoid ctl (g.toI : Instr nS (6 * wid p) l) := by
  cases g <;> trivial

include hT in
theorem sfull_frozen (C : Circ nC (6 * wid p) l) :
    ∀ i ∈ Sfull e C reg cs0 cs2, FrozenBy (ctlOf e reg) i ∧ QAvoid (ctlOf e reg) i := by
  intro i hi
  unfold Sfull tailC at hi
  simp only [List.mem_append, List.mem_map] at hi
  rcases hi with ⟨i0, hi0, rfl⟩ | ⟨pr, hpr, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨pr, hpr, rfl⟩ | ⟨g, hg, rfl⟩
  · exact frozen_mapI (pC e) (ctlOf e reg) (fun a j => pC_ne_pP e a _) i0
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpr
    exact ⟨fun q hq => pP_ne_pK e _ _ hq, trivial⟩
  · refine ⟨frozen_toI _ g (fun j hj => ?_), qavoid_toI _ g⟩
    rcases hT.in0 g hg with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    · exact pC_ne_pP e _ _ (ha.trans hj.symm)
    · exact pN_ne_pP e _ _ (ha.trans hj.symm)
    · exact pQ1_ne_pP e _ _ (ha.trans hj.symm)
  · rcases qList_mem e pr hpr with rfl | ⟨i, rfl⟩
    · exact ⟨fun q j hq => pP_ne_pY e _ _ hq, fun a j => pZ_ne_pP e _ _⟩
    · exact ⟨fun q j hq => pP_ne_pY e _ _ hq, fun a j => pN_ne_pP e _ _⟩
  · refine ⟨frozen_toI _ g (fun j hj => ?_), qavoid_toI _ g⟩
    rcases hT.in2 g hg with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases a with a | a | a
      · exact pK_ne_pP e _ _ (ha.trans hj.symm)
      · exact pC_ne_pP e _ _ (ha.trans hj.symm)
      · exact pY_ne_pP e _ _ (ha.trans hj.symm)
    · exact pF_ne_pP e _ (ha.trans hj.symm)
    · exact pQ2_ne_pP e _ _ (ha.trans hj.symm)


section Stages
variable (O : Bits (6 * wid p) → Bits l)

/-- Stage one: the ratio register is copied. -/
theorem stage_cpy (hreg : Function.Injective reg) (b : Bits nS) :
    (∀ q, (∀ j, pK e j ≠ q) → effs O ((cpyList e reg).map (fun pr => (Instr.cnot pr.1 pr.2 : Instr nS (6 * wid p) l))) b q = b q) ∧
    ∀ j, effs O ((cpyList e reg).map (fun pr => (Instr.cnot pr.1 pr.2 : Instr nS (6 * wid p) l))) b (pK e j) =
      xor (b (pK e j)) (b (pP e (reg j))) := by
  have hd : ∀ pr ∈ cpyList e reg, ∀ pr' ∈ cpyList e reg, pr.1 ≠ pr'.2 := by
    intro pr hpr pr' hpr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpr
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hpr'
    exact pP_ne_pK e _ _
  have hp : (cpyList e reg).Pairwise (fun pr pr' => pr.2 ≠ pr'.2) := by
    unfold cpyList
    rw [List.pairwise_ofFn]
    intro i j hij h
    exact absurd (pK_inj e h) (ne_of_lt hij)
  rw [effs_cnots O _ b hd hp]
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · have : ¬ ∃ pr ∈ cpyList e reg, pr.2 = q ∧ b pr.1 = true := by
      rintro ⟨pr, hpr, h2, -⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpr
      exact hq j h2
    simp [this]
  · have : (∃ pr ∈ cpyList e reg, pr.2 = pK e j ∧ b pr.1 = true) ↔ b (pP e (reg j)) = true := by
      constructor
      · rintro ⟨pr, hpr, h2, h3⟩
        obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hpr
        have := pK_inj e h2
        subst this
        exact h3
      · intro h
        exact ⟨(pP e (reg j), pK e j), List.mem_ofFn.mpr ⟨j, rfl⟩, rfl, h⟩
    simp only [this]
    rfl


include hT in
theorem stage_L0 (b : Bits nS) (hb : ∀ k, b (pQ1 e k) = false) :
    effs O (cs0.map (CG.toI : CG nS → Instr nS (6 * wid p) l)) b =
      xr (pN e) (F0 p (fun ij => b (tinGen e out ij))) b := by
  rw [effs_map_toI]
  exact hT.sem0 b (by rintro q ⟨k, rfl⟩; exact hb k)

include hT in
theorem stage_L2 (b : Bits nS) (hb : ∀ k, b (pQ2 e k) = false) :
    effs O (cs2.map (CG.toI : CG nS → Instr nS (6 * wid p) l)) b =
      xr (fun _ : Unit => pF e) (flagF known (fun i => b (tin2 e out i))) b := by
  rw [effs_map_toI]
  exact hT.sem2 b (by rintro q ⟨k, rfl⟩; exact hb k)

theorem stage_q (b : Bits nS) :
    effs O ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr nS (6 * wid p) l))) b =
      fun q => xor (b q) (decide (∃ pr ∈ qList (p := p) (l := l) e, ∃ j, pr.2 j = q ∧
        O (fun a => b (pr.1 a)) j = true)) :=
  effs_queries O _ b (fun pr hpr pr' hpr' a j => qList_in_ne e pr pr' hpr hpr' a j) (qList_pairwise e)

theorem stage_q_off (b : Bits nS) (q : Fin nS) (hq : ∀ kj, pY e kj ≠ q) :
    effs O ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr nS (6 * wid p) l))) b q = b q := by
  rw [stage_q]
  have : ¬ ∃ pr ∈ qList (p := p) (l := l) e, ∃ j, pr.2 j = q ∧ O (fun a => b (pr.1 a)) j = true := by
    rintro ⟨pr, hpr, j, h2, -⟩
    rcases qList_mem e pr hpr with rfl | ⟨i, rfl⟩
    · exact hq _ h2
    · exact hq _ h2
  simp [this]

theorem stage_q0 (b : Bits nS) (j : Fin l) :
    effs O ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr nS (6 * wid p) l))) b (pY e (0, j)) =
      xor (b (pY e (0, j))) (O (fun a => b (pZ e a)) j) := by
  rw [stage_q]
  have : (∃ pr ∈ qList (p := p) (l := l) e, ∃ j', pr.2 j' = pY e (0, j) ∧ O (fun a => b (pr.1 a)) j' = true) ↔
      O (fun a => b (pZ e a)) j = true := by
    constructor
    · rintro ⟨pr, hpr, j', h2, h3⟩
      rcases qList_mem e pr hpr with rfl | ⟨i, rfl⟩
      · have := pY_inj e h2
        simp at this
        subst this
        exact h3
      · have := congrArg Prod.fst (pY_inj e h2)
        exact absurd this (Fin.succ_ne_zero i)
    · intro h
      refine ⟨(fun a => pZ e a, fun j => pY e (0, j)), ?_, j, rfl, h⟩
      unfold qList
      exact List.mem_cons_self
  simp only [this]
  rfl

theorem stage_qi (b : Bits nS) (i : Fin 6) (j : Fin l) :
    effs O ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr nS (6 * wid p) l))) b (pY e (i.succ, j)) =
      xor (b (pY e (i.succ, j))) (O (fun a => b (pN e (i, a))) j) := by
  rw [stage_q]
  have : (∃ pr ∈ qList (p := p) (l := l) e, ∃ j', pr.2 j' = pY e (i.succ, j) ∧ O (fun a => b (pr.1 a)) j' = true) ↔
      O (fun a => b (pN e (i, a))) j = true := by
    constructor
    · rintro ⟨pr, hpr, j', h2, h3⟩
      rcases qList_mem e pr hpr with rfl | ⟨i', rfl⟩
      · have := congrArg Prod.fst (pY_inj e h2)
        exact absurd this.symm (Fin.succ_ne_zero i)
      · have := pY_inj e h2
        simp at this
        obtain ⟨h1, h2'⟩ := this
        subst h1; subst h2'
        exact h3
    · intro h
      refine ⟨((fun a => pN e (i, a)), (fun j => pY e (i.succ, j))), ?_, j, rfl, h⟩
      unfold qList
      exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [this]
  rfl


end Stages

end Spec

section Chain
variable {p : ℕ} [Fact p.Prime] {l nC nP P1 P2 nS : ℕ} {e : QT p l nC nP P1 P2 ≃ Fin nS}

/-- The block of bits of generator `i` in the output string. -/
def blkOf (w : Bits (6 * (6 * wid p))) (i : Fin 6) : Bits (6 * wid p) := fun j => w (finProdFinEquiv (i, j))

/-- The event that the tail sets the flag, as a function of the ratio, the oracle and the measured string. -/
noncomputable def flagB (known : U4 p) (O : Bits (6 * wid p) → Bits l) (ρ : Bits (wid p))
    (w : Bits (6 * (6 * wid p))) : Bool :=
  decide (∃ i : Fin 6, acceptBit p ρ (blkOf w i) (encodeU known) = true ∧
    O (fun _ => false) = O (nrmF p (blkOf w i)))

/-- The basis state of the control register. -/
noncomputable def bρ (e : QT p l nC nP P1 P2 ≃ Fin nS) (reg : Fin (wid p) → Fin nP) (ρ : Bits (wid p)) : Bits nS :=
  xorInto (ctlOf e reg) ρ (fun _ => false)

theorem flagF_eq (known : U4 p) (v : FIn p l → Bool) :
    flagF known v () = decide (∃ i : Fin 6, acceptBit p (ratBits v) (genBits v i) (encodeU known) = true ∧
      labBits v 0 = labBits v i.succ) := by
  unfold flagF termF
  simp only [Bool.and_eq_true, decide_eq_true_eq]

variable {out : Fin (6 * (6 * wid p)) → Fin nC} {known : U4 p} {cs0 cs2 : List (CG nS)}
  (hT : TailSpec e out known cs0 cs2) (reg : Fin (wid p) → Fin nP)

include hT in
theorem tail_effs (hreg : Function.Injective reg) (hout : Function.Injective out)
    (O : Bits (6 * wid p) → Bits l) (ρ : Bits (wid p)) (cC : Bits nC) :
    (∀ j, effs O (tailC e reg cs0 cs2) (joinE (pC e) (bρ e reg ρ) cC) (ctlOf e reg j) = ρ j) ∧
    effs O (tailC e reg cs0 cs2) (joinE (pC e) (bρ e reg ρ) cC) (pF e) =
      flagB known O ρ (fun k => cC (out k)) := by
  classical
  have hctl_inj : Function.Injective (ctlOf e reg) := fun a b h => hreg (pP_inj e h)
  set bR := bρ e reg ρ with hbR
  have hbR_off : ∀ q, (∀ j, ctlOf e reg j ≠ q) → bR q = false :=
    fun q hq => xorInto_of_not _ _ _ _ hq
  have hbR_ctl : ∀ j, bR (ctlOf e reg j) = ρ j := by
    intro j
    have := xorInto_out (ctlOf e reg) hctl_inj ρ (fun _ => false) j
    simpa [hbR, bρ] using this
  set b0 := joinE (pC e) bR cC with hb0
  have hb0C : ∀ a, b0 (pC e a) = cC a := fun a => joinE_comp (pC e) (pC_inj e) bR cC a
  have hb0o : ∀ q, (∀ a, pC e a ≠ q) → b0 q = bR q := fun q hq => joinE_out (pC e) bR cC q hq
  have hb0ctl : ∀ j, b0 (ctlOf e reg j) = ρ j := by
    intro j; rw [hb0o (ctlOf e reg j) (fun a => pC_ne_pP e a _)]; exact hbR_ctl j
  have hz : ∀ q, (∀ a, pC e a ≠ q) → (∀ j, ctlOf e reg j ≠ q) → b0 q = false :=
    fun q h1 h2 => by rw [hb0o q h1]; exact hbR_off q h2
  have hzK : ∀ j, b0 (pK e j) = false := fun j => hz _ (fun a => pC_ne_pK e a _) (fun j' => pP_ne_pK e _ _)
  have hzN : ∀ x, b0 (pN e x) = false := fun x => hz _ (fun a => pC_ne_pN e a _) (fun j' => pP_ne_pN e _ _)
  have hzZ : ∀ x, b0 (pZ e x) = false := fun x => hz _ (fun a => pC_ne_pZ e a _) (fun j' => pP_ne_pZ e _ _)
  have hzY : ∀ x, b0 (pY e x) = false := fun x => hz _ (fun a => pC_ne_pY e a _) (fun j' => pP_ne_pY e _ _)
  have hzF : b0 (pF e) = false := hz _ (fun a => pC_ne_pF e a) (fun j' => pP_ne_pF e _)
  have hzQ1 : ∀ x, b0 (pQ1 e x) = false := fun x => hz _ (fun a => pC_ne_pQ1 e a _) (fun j' => pP_ne_pQ1 e _ _)
  have hzQ2 : ∀ x, b0 (pQ2 e x) = false := fun x => hz _ (fun a => pC_ne_pQ2 e a _) (fun j' => pP_ne_pQ2 e _ _)
  -- the decomposition of the tail
  have hdec : effs O (tailC e reg cs0 cs2) b0 =
      effs O (cs2.map (CG.toI : CG nS → Instr nS (6 * wid p) l))
        (effs O ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr nS (6 * wid p) l)))
          (effs O (cs0.map (CG.toI : CG nS → Instr nS (6 * wid p) l))
            (effs O ((cpyList e reg).map (fun pr => (Instr.cnot pr.1 pr.2 : Instr nS (6 * wid p) l))) b0))) := by
    unfold tailC
    simp only [effs_append]
  rw [hdec]
  -- stage 1
  obtain ⟨h1a, h1b⟩ := stage_cpy (e := e) reg O hreg b0
  set b1 := effs O ((cpyList e reg).map (fun pr => (Instr.cnot pr.1 pr.2 : Instr nS (6 * wid p) l))) b0 with hb1
  have hb1K : ∀ j, b1 (pK e j) = ρ j := by
    intro j
    rw [h1b j, hzK j]
    have := hb0ctl j
    simp only [ctlOf] at this
    rw [this]; simp
  have hb1o : ∀ q, (∀ j, pK e j ≠ q) → b1 q = b0 q := h1a
  have hb1C : ∀ a, b1 (pC e a) = cC a := fun a => by rw [hb1o _ (fun j => pK_ne_pC e j a)]; exact hb0C a
  have hb1ctl : ∀ j, b1 (ctlOf e reg j) = ρ j := fun j => by
    rw [hb1o (ctlOf e reg j) (fun j' => pK_ne_pP e _ _)]; exact hb0ctl j
  have hb1N : ∀ x, b1 (pN e x) = false := fun x => by rw [hb1o _ (fun j => pK_ne_pN e j x)]; exact hzN x
  have hb1Z : ∀ x, b1 (pZ e x) = false := fun x => by rw [hb1o _ (fun j => pK_ne_pZ e j x)]; exact hzZ x
  have hb1Y : ∀ x, b1 (pY e x) = false := fun x => by rw [hb1o _ (fun j => pK_ne_pY e j x)]; exact hzY x
  have hb1F : b1 (pF e) = false := by rw [hb1o _ (fun j => pK_ne_pF e j)]; exact hzF
  have hb1Q1 : ∀ x, b1 (pQ1 e x) = false := fun x => by rw [hb1o _ (fun j => pK_ne_pQ1 e j x)]; exact hzQ1 x
  have hb1Q2 : ∀ x, b1 (pQ2 e x) = false := fun x => by rw [hb1o _ (fun j => pK_ne_pQ2 e j x)]; exact hzQ2 x
  -- stage 2
  have h2 := stage_L0 (e := e) (out := out) (known := known) hT O b1 hb1Q1
  set b2 := effs O (cs0.map (CG.toI : CG nS → Instr nS (6 * wid p) l)) b1 with hb2
  have hgen : (fun ij => b1 (tinGen e out ij)) = fun ij => cC (out (finProdFinEquiv ij)) := by
    funext ij; exact hb1C _
  have hb2o : ∀ q, (∀ x, pN e x ≠ q) → b2 q = b1 q := fun q hq => by
    rw [h2]; exact xr_of_not hq
  have hb2N : ∀ i j, b2 (pN e (i, j)) = nrmF p (blkOf (fun k => cC (out k)) i) j := by
    intro i j
    rw [h2, xr_at (pN_inj e), hb1N, hgen]
    simp only [F0, Bool.false_xor]
    rfl
  have hb2C : ∀ a, b2 (pC e a) = cC a := fun a => by rw [hb2o _ (fun x => pN_ne_pC e x a)]; exact hb1C a
  have hb2ctl : ∀ j, b2 (ctlOf e reg j) = ρ j := fun j => by
    rw [hb2o (ctlOf e reg j) (fun x => pN_ne_pP e x _)]; exact hb1ctl j
  have hb2K : ∀ j, b2 (pK e j) = ρ j := fun j => by rw [hb2o _ (fun x => pN_ne_pK e x j)]; exact hb1K j
  have hb2Z : ∀ x, b2 (pZ e x) = false := fun x => by rw [hb2o _ (fun y => pN_ne_pZ e y x)]; exact hb1Z x
  have hb2Y : ∀ x, b2 (pY e x) = false := fun x => by rw [hb2o _ (fun y => pN_ne_pY e y x)]; exact hb1Y x
  have hb2F : b2 (pF e) = false := by rw [hb2o _ (fun y => pN_ne_pF e y)]; exact hb1F
  have hb2Q2 : ∀ x, b2 (pQ2 e x) = false := fun x => by rw [hb2o _ (fun y => pN_ne_pQ2 e y x)]; exact hb1Q2 x
  -- stage 3
  set b3 := effs O ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr nS (6 * wid p) l))) b2 with hb3
  have hb3o : ∀ q, (∀ kj, pY e kj ≠ q) → b3 q = b2 q := fun q hq => stage_q_off (e := e) O b2 q hq
  have hb3Y0 : ∀ j, b3 (pY e (0, j)) = O (fun a => b2 (pZ e a)) j := by
    intro j
    rw [hb3, stage_q0 (e := e) O b2 j, hb2Y]; simp
  have hb3Yi : ∀ i j, b3 (pY e (i.succ, j)) = O (fun a => b2 (pN e (i, a))) j := by
    intro i j
    rw [hb3, stage_qi (e := e) O b2 i j, hb2Y]; simp
  have hb3C : ∀ a, b3 (pC e a) = cC a := fun a => by rw [hb3o _ (fun x => pY_ne_pC e x a)]; exact hb2C a
  have hb3ctl : ∀ j, b3 (ctlOf e reg j) = ρ j := fun j => by
    rw [hb3o (ctlOf e reg j) (fun x => pY_ne_pP e x _)]; exact hb2ctl j
  have hb3K : ∀ j, b3 (pK e j) = ρ j := fun j => by rw [hb3o _ (fun x => pY_ne_pK e x j)]; exact hb2K j
  have hb3F : b3 (pF e) = false := by rw [hb3o _ (fun x => pY_ne_pF e x)]; exact hb2F
  have hb3Q2 : ∀ x, b3 (pQ2 e x) = false := fun x => by rw [hb3o _ (fun y => pY_ne_pQ2 e y x)]; exact hb2Q2 x
  -- stage 4
  have h4 := stage_L2 (e := e) (out := out) (known := known) hT O b3 hb3Q2
  rw [h4]
  have hv : (fun i => b3 (tin2 e out i)) = fun i => Sum.elim (fun j => ρ j) (Sum.elim (fun ij => cC (out (finProdFinEquiv ij)))
      (fun kj => b3 (pY e kj))) i := by
    funext i
    rcases i with j | ij | kj
    · exact hb3K j
    · exact hb3C _
    · rfl
  have hfi : Function.Injective (fun _ : Unit => pF e) := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨fun j => ?_, ?_⟩
  · rw [xr_of_not (out := fun _ : Unit => pF e) (q := ctlOf e reg j) (fun _ => pF_ne_pP e _)]
    exact hb3ctl j
  · have hx := xr_at hfi (flagF known (fun i => b3 (tin2 e out i))) b3 ()
    rw [hx, hb3F, flagF_eq]
    have hrat : ratBits (fun i => b3 (tin2 e out i)) = ρ := by
      funext j; exact hb3K j
    have hgen : ∀ i, genBits (fun i => b3 (tin2 e out i)) i = blkOf (fun k => cC (out k)) i := by
      intro i; funext j; exact hb3C _
    have hlab0 : labBits (fun i => b3 (tin2 e out i)) 0 = O (fun _ => false) := by
      funext j
      show b3 (pY e (0, j)) = O (fun _ => false) j
      rw [hb3Y0 j]
      have : (fun a => b2 (pZ e a)) = fun _ => false := funext hb2Z
      rw [this]
    have hlabi : ∀ i : Fin 6, labBits (fun i => b3 (tin2 e out i)) i.succ =
        O (nrmF p (blkOf (fun k => cC (out k)) i)) := by
      intro i
      funext j
      show b3 (pY e (i.succ, j)) = O (nrmF p (blkOf (fun k => cC (out k)) i)) j
      rw [hb3Yi i j]
      have : (fun a => b2 (pN e (i, a))) = nrmF p (blkOf (fun k => cC (out k)) i) := funext (hb2N i)
      rw [this]
    unfold flagB
    simp only [Bool.false_xor, hrat, hgen, hlab0, hlabi]


/-- Sum of the output probabilities over a set of outcomes. -/
theorem sum_flag {n m l k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (out : Fin k → Fin n)
    (g : Bits k → Bool) :
    ∑ w : Bits k, (if g w = true then outProb O C out w else 0) =
      ∑ b : Bits n, ‖run O C (basis (fun _ => false)) b‖ ^ 2 * (if g (fun j => b (out j)) = true then 1 else 0) := by
  unfold outProb
  have h1 : ∀ w : Bits k, (if g w = true then ∑ b : Bits n, (if ∀ j, b (out j) = w j then ‖run O C (basis (fun _ => false)) b‖ ^ 2 else 0) else 0) =
      ∑ b : Bits n, (if g w = true then (if ∀ j, b (out j) = w j then ‖run O C (basis (fun _ => false)) b‖ ^ 2 else 0) else 0) := by
    intro w
    by_cases hw : g w = true <;> simp [hw]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (fun j => b (out j))]
  · by_cases hg : g (fun j => b (out j)) = true <;> simp [hg]
  · intro w _ hw
    have : ¬ ∀ j, b (out j) = w j := fun hh => hw (funext fun j => (hh j).symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem supp_run {nS w m l : ℕ} (ctl : Fin w → Fin nS) (ρ : Bits w) (O : Bits m → Bits l) :
    ∀ (S : Circ nS m l), (∀ i ∈ S, FrozenBy ctl i) → ∀ ψ : Bits nS → ℂ, Supp ctl ρ ψ → Supp ctl ρ (run O S ψ)
  | [], _, ψ, h => h
  | i :: S, hf, ψ, h => by
      show Supp ctl ρ (run O S (i.apply O ψ))
      exact supp_run ctl ρ O S (fun j hj => hf j (List.mem_cons_of_mem _ hj)) _
        (supp_apply ctl ρ O i (hf i List.mem_cons_self) ψ h)

include hT in
theorem sfull_supp (hreg : Function.Injective reg) (C : Circ nC (6 * wid p) l)
    (O : Bits (6 * wid p) → Bits l) (ρ : Bits (wid p)) :
    Supp (ctlOf e reg) ρ (run O (Sfull e C reg cs0 cs2) (basis (bρ e reg ρ))) := by
  refine supp_run _ ρ O _ (fun i hi => (sfull_frozen hT reg C i hi).1) _ ?_
  intro b hb
  have : b = bρ e reg ρ := by
    by_contra h; simp [basis, h] at hb
  subst this
  funext j
  have hinj : Function.Injective (ctlOf e reg) := fun a b h => hreg (pP_inj e h)
  have := xorInto_out (ctlOf e reg) hinj ρ (fun _ => false) j
  simpa [readReg, bρ] using this

include hT in
theorem tail_mass (hreg : Function.Injective reg) (hout : Function.Injective out)
    (C : Circ nC (6 * wid p) l) (O : Bits (6 * wid p) → Bits l) (ρ σ : Bits (wid p)) :
    ∑ b : Bits nS, (if b (pF e) = true ∧ readReg (ctlOf e reg) b = σ then
        ‖run O (Sfull e C reg cs0 cs2) (basis (bρ e reg ρ)) b‖ ^ 2 else 0) =
      if σ = ρ then ∑ w : Bits (6 * (6 * wid p)),
        (if flagB known O ρ w = true then outProb O C out w else 0) else 0 := by
  classical
  have hctl_inj : Function.Injective (ctlOf e reg) := fun a b h => hreg (pP_inj e h)
  set bR := bρ e reg ρ with hbR
  have hbR_off : ∀ q, (∀ j, ctlOf e reg j ≠ q) → bR q = false :=
    fun q hq => xorInto_of_not _ _ _ _ hq
  set T := tailC e reg cs0 cs2 with hTdef
  have hperm := tail_permwf hT reg
  have hrun : run O (Sfull e C reg cs0 cs2) (basis bR) =
      fun b => tens (pC e) bR (run O C (basis (fun _ => false))) (effs O T.reverse b) := by
    unfold Sfull
    rw [run_append_circ, run_map_basis (pC e) (pC_inj e) O bR C]
    have h0 : (fun a => bR (pC e a)) = fun _ => false :=
      funext fun a => hbR_off _ (fun j => (pC_ne_pP e a _).symm)
    rw [h0]
    exact run_perm O T (fun i hi => (hperm i hi).1) _
  rw [hrun]
  set ψC := run O C (basis (fun _ => false)) with hψC
  set Pm := permEquiv O T hperm with hPm
  have hsum := Equiv.sum_comp Pm (fun b : Bits nS => if b (pF e) = true ∧ readReg (ctlOf e reg) b = σ then
      ‖tens (pC e) bR ψC (effs O T.reverse b)‖ ^ 2 else 0)
  rw [← hsum]
  have hP : ∀ c, Pm c = effs O T c := fun c => rfl
  have h2 : ∀ c : Bits nS, (if (Pm c) (pF e) = true ∧ readReg (ctlOf e reg) (Pm c) = σ then
      ‖tens (pC e) bR ψC (effs O T.reverse (Pm c))‖ ^ 2 else 0) =
      ‖tens (pC e) bR ψC c‖ ^ 2 * (if (effs O T c) (pF e) = true ∧ readReg (ctlOf e reg) (effs O T c) = σ then 1 else 0) := by
    intro c
    rw [hP, effs_rev_effs O T hperm]
    by_cases h : (effs O T c) (pF e) = true ∧ readReg (ctlOf e reg) (effs O T c) = σ <;> simp [h]
  simp only [h2]
  rw [sum_tens (pC e) (pC_inj e) bR ψC (fun c => if (effs O T c) (pF e) = true ∧ readReg (ctlOf e reg) (effs O T c) = σ then 1 else 0)]
  have h3 : ∀ cC : Bits nC, (if (effs O T (joinE (pC e) bR cC)) (pF e) = true ∧
      readReg (ctlOf e reg) (effs O T (joinE (pC e) bR cC)) = σ then (1 : ℝ) else 0) =
      if σ = ρ then (if flagB known O ρ (fun k => cC (out k)) = true then 1 else 0) else 0 := by
    intro cC
    obtain ⟨he1, he2⟩ := tail_effs hT reg hreg hout O ρ cC
    rw [he2]
    have hr : readReg (ctlOf e reg) (effs O T (joinE (pC e) bR cC)) = ρ := by
      funext j; exact he1 j
    rw [hr]
    by_cases h1 : σ = ρ
    · subst h1
      by_cases h2 : flagB known O σ (fun k => cC (out k)) = true <;> simp [h2]
    · have h1' : ¬ρ = σ := fun h => h1 h.symm
      simp [h1, h1']
  simp only [h3]
  by_cases hσ : σ = ρ
  · simp only [hσ, if_true]
    rw [sum_flag O C out (flagB known O ρ)]
  · simp [hσ]

end Chain


section Exists
variable {p : ℕ} [Fact p.Prime]

/-- Size of the six parallel normalisers. -/
def N0 (c p l : ℕ) : ℕ := (20 * twC c + 30000) * Bq p l

/-- The size constant of the tail. -/
def Kt (c : ℕ) : ℕ := 100 + (20 * twC c + 30000) + (200 * KAC * (c + 1) + 200000)

theorem Cap_F0 {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) (l : ℕ) :
    Cap (F0 p) (N0 c p l) (N0 c p l) := by
  have hF : ∀ s : Fin 6, Cap (fun (v : Fin 6 × Fin (6 * wid p) → Bool) (k : Fin (6 * wid p)) =>
      nrmF p (fun j => v (s, j)) k) _ _ :=
    fun s => Cap.pre (fun j : Fin (6 * wid p) => (s, j)) (Cap_nrm p hc hp)
  have h := Cap.par (S := Fin 6) (κ0 := Fin (6 * wid p)) hF
  have hl := wid_le_sq p
  refine (h.congr rfl).mono ?_ ?_
  · unfold N0 Bq Nn
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (twC c * wid p ^ 2), Nat.zero_le (twC c * wid p), Nat.zero_le (twC c * l), Nat.zero_le (twC c)]
  · unfold N0 Bq Nn
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (twC c * wid p ^ 2), Nat.zero_le (twC c * wid p), Nat.zero_le (twC c * l), Nat.zero_le (twC c)]


theorem tail_exists {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) {l nC : ℕ} (C : Circ nC (6 * wid p) l)
    (hCwf : ∀ i ∈ C, i.WF) (out : Fin (6 * (6 * wid p)) → Fin nC) (hout : Function.Injective out)
    (known : U4 p) {nP : ℕ} (reg : Fin (wid p) → Fin nP) (hreg : Function.Injective reg) :
    ∃ (nS : ℕ) (S : Circ nS (6 * wid p) l) (posP : Fin nP → Fin nS) (fl : Fin nS),
      Function.Injective posP ∧ (∀ i ∈ S, i.WF) ∧
      (∀ i ∈ S, FrozenBy (posP ∘ reg) i ∧ QAvoid (posP ∘ reg) i) ∧
      nS ≤ nC + nP + Kt c * Bq p l ∧ S.length ≤ C.length + Kt c * Bq p l ∧
      queries S = queries C + 7 ∧
      ∀ (O : Bits (6 * wid p) → Bits l) (ρ : Bits (wid p)),
        Supp (posP ∘ reg) ρ (run O S (basis (xorInto (posP ∘ reg) ρ (fun _ => false)))) ∧
        ∀ σ : Bits (wid p), ∑ b : Bits nS, (if b fl = true ∧ readReg (posP ∘ reg) b = σ then
            ‖run O S (basis (xorInto (posP ∘ reg) ρ (fun _ => false))) b‖ ^ 2 else 0) =
          if σ = ρ then ∑ w : Bits (6 * (6 * wid p)),
            (if flagB known O ρ w = true then outProb O C out w else 0) else 0 := by
  classical
  set P1 := N0 c p l with hP1
  set P2 := Nf c p l with hP2
  let Q := QT p l nC nP P1 P2
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  have hcap0 := Cap_F0 hc hp l
  have hcap2 := Cap_flag (l := l) hc hp known
  have hin : Function.Injective (tinGen e out) := by
    intro a b h
    have h1 := pC_inj e h
    exact finProdFinEquiv.injective (hout h1)
  obtain ⟨cs0, wf0, len0, in0, sem0⟩ := hcap0.place (tin := tinGen e out) (tout := pN e) (s := pQ1 e) hin
    (pN_inj e) (fun i j => pC_ne_pN e _ _) (pQ1_inj e) (fun i k => pC_ne_pQ1 e _ _)
    (fun j k => pN_ne_pQ1 e _ _) (by omega)
  have hin2 : Function.Injective (tin2 e out) := by
    refine Function.Injective.sumElim (pK_inj e) (Function.Injective.sumElim hin (pY_inj e)
      (fun a b => pC_ne_pY e _ _)) ?_
    intro a b
    rcases b with b | b
    · exact pK_ne_pC e _ _
    · exact pK_ne_pY e _ _
  obtain ⟨cs2, wf2, len2, in2, sem2⟩ := hcap2.place (tin := tin2 e out) (tout := fun _ : Unit => pF e)
    (s := pQ2 e) hin2 (fun _ _ _ => Subsingleton.elim _ _)
    (by
      intro i j
      rcases i with i | i | i
      · exact pK_ne_pF e _
      · exact pC_ne_pF e _
      · exact pY_ne_pF e _)
    (pQ2_inj e)
    (by
      intro i k
      rcases i with i | i | i
      · exact pK_ne_pQ2 e _ _
      · exact pC_ne_pQ2 e _ _
      · exact pY_ne_pQ2 e _ _)
    (fun j k => pF_ne_pQ2 e _) (by omega)
  have hT : TailSpec e out known cs0 cs2 := ⟨wf0, in0, sem0, wf2, in2, sem2⟩
  refine ⟨Fintype.card Q, Sfull e C reg cs0 cs2, pP e, pF e, pP_inj e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold Sfull at hi
    rw [List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨i0, hi0, rfl⟩ := List.mem_map.mp hi
      exact mapI_wf (pC e) (pC_inj e) i0 (hCwf i0 hi0)
    · exact (tail_permwf hT reg i hi).2
  · exact sfull_frozen hT reg C
  · have hcard : Fintype.card Q = nC + nP + wid p + 6 * (6 * wid p) + 6 * wid p + 7 * l + 1 + P1 + P2 := by
      simp only [Q, QT, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
      ring
    rw [hcard, hP1, hP2]
    unfold N0 Nf Kt
    nlinarith [W_le_Bq p l, l_le_Bq p l, one_le_Bq p l, Nat.zero_le (twC c * Bq p l),
      Nat.zero_le (KAC * (c + 1) * Bq p l), Nat.zero_le (KAC * c * Bq p l), Nat.zero_le (KAC * Bq p l),
      Nat.zero_le (c * Bq p l)]
  · have hl : (Sfull e C reg cs0 cs2).length = C.length + (wid p + cs0.length + 7 + cs2.length) := by
      unfold Sfull tailC qList cpyList
      simp only [List.length_append, List.length_map, List.length_ofFn, List.length_cons]
      ring
    rw [hl]
    have h1 : cs0.length ≤ N0 c p l := len0
    have h2 : cs2.length ≤ Nf c p l := len2
    unfold N0 Nf at *
    unfold Kt
    nlinarith [W_le_Bq p l, one_le_Bq p l, Nat.zero_le (twC c * Bq p l),
      Nat.zero_le (KAC * (c + 1) * Bq p l), Nat.zero_le (KAC * c * Bq p l), Nat.zero_le (KAC * Bq p l),
      Nat.zero_le (c * Bq p l)]
  · unfold queries Sfull tailC
    rw [List.countP_append, List.countP_append, List.countP_append, List.countP_append]
    have hq0 : ((cpyList e reg).map (fun pr => (Instr.cnot pr.1 pr.2 : Instr (Fintype.card Q) (6 * wid p) l))).countP
        Instr.isQuery = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      obtain ⟨pr, _, rfl⟩ := List.mem_map.mp ha
      simp [Instr.isQuery]
    have hq1 := countP_toI' (m := 6 * wid p) (l := l) cs0
    have hq3 := countP_toI' (m := 6 * wid p) (l := l) cs2
    have hq2 : ((qList e).map (fun pr => (Instr.query pr.1 pr.2 : Instr (Fintype.card Q) (6 * wid p) l))).countP
        Instr.isQuery = 7 := by
      rw [List.countP_eq_length.mpr]
      · unfold qList; simp
      · intro a ha
        obtain ⟨pr, _, rfl⟩ := List.mem_map.mp ha
        rfl
    have hqm := queries_map (pC e) C
    unfold queries at hqm
    rw [hqm, hq0, hq1, hq2, hq3]
  · intro O ρ
    exact ⟨sfull_supp hT reg hreg C O ρ, fun σ => tail_mass hT reg hreg hout C O ρ σ⟩

end Exists

end U03W3
