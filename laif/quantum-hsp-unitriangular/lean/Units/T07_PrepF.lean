import Mathlib
import UnitriHSPMain
import Targets.QModel
import Units.T07_PrepE

/-!
# Normalisation, first and last gate

The set of bit strings of width `wid p` with value in `[1, p-1]` has `p - 1` elements, and the
constant ladder qubit is switched on at the start and off at the end.
-/

namespace Targets
open scoped Classical

/-- Bit strings of width `wid p` whose value lies in `[1, p-1]`. -/
noncomputable def Sset (p : ℕ) : Finset (Bits (wid p)) :=
  Finset.univ.filter (fun y => 1 ≤ natOfBits y ∧ natOfBits y < p)

theorem natOfBits_eq_equiv {w : ℕ} (y : Bits w) :
    natOfBits y = (finFunctionFinEquiv (fun i : Fin w => if y i then (1 : Fin 2) else 0) : ℕ) := by
  rw [finFunctionFinEquiv_apply]
  unfold natOfBits
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y i <;> simp [h]

theorem card_Sset (p : ℕ) (hp : 0 < p) : (Sset p).card = p - 1 := by
  set w := wid p with hw
  have hpw : p ≤ 2 ^ w := (Nat.lt_size_self p).le
  let F : Bits w → Fin (2 ^ w) := fun y =>
    finFunctionFinEquiv (fun i : Fin w => if y i then (1 : Fin 2) else 0)
  have hFval : ∀ y, (F y : ℕ) = natOfBits y := fun y => (natOfBits_eq_equiv y).symm
  have hinj : Function.Injective F := by
    intro y y' h
    have := finFunctionFinEquiv.injective h
    funext i
    have := congrFun this i
    by_cases h1 : y i <;> by_cases h2 : y' i <;> simp_all
  have hbij : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp
  let E := Equiv.ofBijective F hbij
  have hcard := Finset.card_equiv E (s := Sset p)
    (t := Finset.univ.filter (fun t : Fin (2 ^ w) => 1 ≤ t.val ∧ t.val < p)) (by
      intro y
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
      show _ ↔ 1 ≤ (F y : ℕ) ∧ (F y : ℕ) < p
      rw [hFval])
  rw [hcard]
  have : (Finset.univ.filter (fun t : Fin (2 ^ w) => 1 ≤ t.val ∧ t.val < p)).map Fin.valEmbedding =
      Finset.Ico 1 p := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro h; exact ⟨⟨x, by omega⟩, h, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this]
  simp

variable (w : ℕ)

theorem dq_self (q : Fin (2 * w + 1)) : dq w q.val = q := Fin.ext (dq_val w q.2)

/-- The basis states reached from the zero state by flipping the constant qubit. -/
theorem flip_zero_iff (b : Bits (2 * w + 1)) :
    Function.update b (dq w w) (!b (dq w w)) = (fun _ => false) ↔
      Zc w b ∧ ∀ j, j < w → b (dq w j) = false := by
  constructor
  · intro h
    have hq : ∀ q, Function.update b (dq w w) (!b (dq w w)) q = false := fun q => by rw [h]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0
        have := hq (dq w w)
        simp at this
        simp [this]
      · have := hq (dq w (w + i))
        rw [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))] at this
        simp [this, hi0]
    · have := hq (dq w j)
      rwa [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))] at this
  · rintro ⟨hz, hd⟩
    funext q
    obtain ⟨n, hn⟩ := q
    have hq : (⟨n, hn⟩ : Fin (2 * w + 1)) = dq w n := (dq_self w ⟨n, hn⟩).symm
    rw [hq]
    by_cases h1 : n < w
    · rw [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))]
      exact hd _ h1
    · by_cases h2 : n = w
      · subst h2
        have := hz 0 (Nat.zero_le _)
        simp at this
        simp [this]
      · have := hz (n - w) (by omega)
        rw [show w + (n - w) = n by omega] at this
        rw [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega)), this]
        have : ¬ (n - w = 0) := by omega
        simp [this]

theorem init_state (O : Bits 0 → Bits 0) (S : Finset (Bits w)) (hS : 0 < S.card) :
    run O [Instr.x (dq w w)] (basis (fun _ => false)) = psi w S 0 := by
  funext b
  show basis (fun _ => false) (Function.update b (dq w w) (!b (dq w w))) = psi w S 0 b
  unfold basis psi
  by_cases h : Zc w b ∧ ∀ j, j < w → b (dq w j) = false
  · rw [if_pos ((flip_zero_iff w b).mpr h), if_pos ⟨h.1, fun j _ hj => h.2 j hj⟩, Ncnt_zero]
    have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    rw [div_self this]
    simp
  · rw [if_neg (fun h' => h ((flip_zero_iff w b).mp h')), if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨h1, fun j hj => h2 j (Nat.zero_le _) hj⟩

theorem anc_iff {p : ℕ} (b : Bits (2 * wid p + 1)) :
    (∀ q, (∀ j : Fin (wid p), dq (wid p) j.val ≠ q) → b q = false) ↔
      ∀ i, i ≤ wid p → b (dq (wid p) (wid p + i)) = false := by
  set w := wid p
  constructor
  · intro h i hi
    apply h
    intro j hj
    exact dq_ne w (by omega) (by omega) (by omega) hj
  · intro h q hq
    have hq' : q = dq w q.val := (dq_self w q).symm
    have : ¬ q.val < w := fun hlt => hq ⟨q.val, hlt⟩ (dq_self w q)
    have := h (q.val - w) (by omega)
    rw [show w + (q.val - w) = q.val by omega] at this
    rwa [dq_self] at this

theorem final_state (O : Bits 0 → Bits 0) (S : Finset (Bits w)) :
    run O [Instr.x (dq w w)] (psi w S w) = fun b =>
      if (∀ i, i ≤ w → b (dq w (w + i)) = false) then
        ((Real.sqrt (((if data w b ∈ S then 1 else 0 : ℕ) : ℝ) / (S.card : ℝ)) : ℝ) : ℂ) else 0 := by
  funext b
  show psi w S w (Function.update b (dq w w) (!b (dq w w))) = _
  have hZ : Zc w (Function.update b (dq w w) (!b (dq w w))) ↔
      ∀ i, i ≤ w → b (dq w (w + i)) = false := by
    unfold Zc
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · rw [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))]
      simp [hi0]
  have hdata : data w (Function.update b (dq w w) (!b (dq w w))) = data w b := by
    funext j
    simp only [data]
    rw [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))]
  unfold psi
  rw [hdata, Ncnt_full]
  by_cases h : ∀ i, i ≤ w → b (dq w (w + i)) = false
  · rw [if_pos ⟨hZ.mpr h, fun j hj hjw => by omega⟩, if_pos h]
  · rw [if_neg (fun h' => h (hZ.mp h'.1)), if_neg h]

end Targets
