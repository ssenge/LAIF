import Mathlib
import U04W1_Rev
import U04W1_Abs

/-!
# From the unbounded memory to a fixed number of wires

Gates with valid addresses below `w` are translated to gates on `w` wires, and the translation
commutes with the extension of a bit vector by zeros to an unbounded memory.
-/

namespace U04W1

/-- Extension of a bit vector on `w` wires by zeros. -/
def ext {w : ℕ} (s : Fin w → Bool) : Mem := fun n => if h : n < w then s ⟨n, h⟩ else false

/-- Translation of a gate; gates with an address out of range or not distinct are dropped. -/
def AG.toR (w : ℕ) : AG → List (RGate w)
  | .x a => if h : a < w then [RGate.x ⟨a, h⟩] else []
  | .cnot a b =>
    if h : a < w ∧ b < w ∧ a ≠ b then
      [RGate.cnot ⟨a, h.1⟩ ⟨b, h.2.1⟩ (fun e => h.2.2 (congrArg Fin.val e))]
    else []
  | .toff a b c =>
    if h : a < w ∧ b < w ∧ c < w ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
      [RGate.toff ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩ (fun e => h.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2.2 (congrArg Fin.val e))]
    else []

/-- Translation of a program. -/
def toR (w : ℕ) (L : List AG) : RCirc w := L.flatMap (AG.toR w)

theorem length_toR (w : ℕ) (L : List AG) : (toR w L).length ≤ L.length := by
  induction L with
  | nil => simp [toR]
  | cons g L ih =>
    unfold toR at *
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : (g.toR w).length ≤ 1 := by
      cases g <;> simp only [AG.toR] <;> split_ifs <;> simp
    omega

theorem run_single' {w : ℕ} (g : RGate w) (s : Fin w → Bool) : RCirc.run [g] s = g.apply s := rfl

theorem toR_single (w : ℕ) (g : AG) (hv : g.valid) (ha : ∀ a ∈ g.addrs, a < w)
    (s : Fin w → Bool) : ext (RCirc.run (g.toR w) s) = g.apply (ext s) := by
  cases g with
  | x a =>
    have h : a < w := ha a (by simp [AG.addrs])
    simp only [AG.toR, h, dite_true]
    funext n
    by_cases hn : n < w
    · by_cases hna : n = a
      · subst hna; simp [ext, run_single', RGate.apply, AG.apply, hn]
      · simp [ext, run_single', RGate.apply, AG.apply, hn, hna, Fin.ext_iff]
    · have : n ≠ a := fun e => hn (e ▸ h)
      simp [ext, run_single', RGate.apply, AG.apply, hn, this]
  | cnot a b =>
    have h1 : a < w := ha a (by simp [AG.addrs])
    have h2 : b < w := ha b (by simp [AG.addrs])
    have h : a < w ∧ b < w ∧ a ≠ b := ⟨h1, h2, hv⟩
    rw [AG.toR, dif_pos h]
    funext n
    by_cases hn : n < w
    · by_cases hnb : n = b
      · subst hnb; simp [ext, run_single', RGate.apply, AG.apply, hn, h1]
      · simp [ext, run_single', RGate.apply, AG.apply, hn, hnb, Fin.ext_iff]
    · have : n ≠ b := fun e => hn (e ▸ h2)
      simp [ext, run_single', RGate.apply, AG.apply, hn, this]
  | toff a b c =>
    have h1 : a < w := ha a (by simp [AG.addrs])
    have h2 : b < w := ha b (by simp [AG.addrs])
    have h3 : c < w := ha c (by simp [AG.addrs])
    have h : a < w ∧ b < w ∧ c < w ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨h1, h2, h3, hv⟩
    rw [AG.toR, dif_pos h]
    funext n
    by_cases hn : n < w
    · by_cases hnc : n = c
      · subst hnc; simp [ext, run_single', RGate.apply, AG.apply, hn, h1, h2]
      · simp [ext, run_single', RGate.apply, AG.apply, hn, hnc, Fin.ext_iff]
    · have : n ≠ c := fun e => hn (e ▸ h3)
      simp [ext, run_single', RGate.apply, AG.apply, hn, this]

theorem toR_run (w : ℕ) (L : List AG) (hL : ∀ g ∈ L, g.valid ∧ ∀ a ∈ g.addrs, a < w)
    (s : Fin w → Bool) : ext (RCirc.run (toR w L) s) = runA L (ext s) := by
  induction L generalizing s with
  | nil => rfl
  | cons g L ih =>
    have hg := hL g (List.mem_cons_self ..)
    unfold toR at *
    rw [List.flatMap_cons, run_append, ih (fun h hh => hL h (List.mem_cons_of_mem _ hh)),
      runA_cons, toR_single w g hg.1 hg.2 s]

end U04W1
