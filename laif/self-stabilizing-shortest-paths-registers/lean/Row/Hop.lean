import Mathlib
import Row.Graph

/-!
# Hop distance in `G(M)`

`HopW w k u v`: `v` is reached from `u` by a walk of at most `k` steps (staying put allowed).
-/

namespace Row

inductive HopW {X : Type*} (w : X → X → Option ℕ) : ℕ → X → X → Prop
  | refl (u : X) : HopW w 0 u u
  | step {k : ℕ} {u v x : X} : HopW w k u v → (w v x).isSome → HopW w (k + 1) u x
  | stay {k : ℕ} {u v : X} : HopW w k u v → HopW w (k + 1) u v

namespace HopW
variable {X : Type*} {w : X → X → Option ℕ}

theorem mono {a : ℕ} {u v : X} (h : HopW w a u v) (b : ℕ) (hb : a ≤ b) : HopW w b u v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction d with
  | zero => simpa using h
  | succ d ih => exact (ih (by omega)).stay

theorem trans {a b : ℕ} {u v x : X} (h1 : HopW w a u v) (h2 : HopW w b v x) : HopW w (a + b) u x := by
  induction h2 with
  | refl => simpa using h1
  | step _ e ih => exact (ih h1).step e
  | stay _ ih => exact (ih h1).stay

theorem single {u v : X} (h : (w u v).isSome) : HopW w 1 u v := by
  simpa using (HopW.refl u).step h

theorem symm (hs : ∀ x y, w x y = w y x) {k : ℕ} {u v : X} (h : HopW w k u v) : HopW w k v u := by
  induction h with
  | refl => exact HopW.refl _
  | @step k u v x _ e ih =>
    have e' : (w x v).isSome := by rw [hs]; exact e
    have := (single e').trans ih
    rwa [Nat.add_comm] at this
  | stay _ ih => exact ih.stay

theorem toF {k : ℕ} {u v : X} (h : HopW w k u v) :
    ∃ f : ℕ → X, f 0 = u ∧ f k = v ∧ ∀ i, i < k → f i = f (i + 1) ∨ (w (f i) (f (i + 1))).isSome := by
  classical
  induction h with
  | refl u => exact ⟨fun _ => u, rfl, rfl, fun i hi => by omega⟩
  | @step k u v x _ e ih =>
    obtain ⟨f, h0, hk, hf⟩ := ih
    refine ⟨fun i => if i ≤ k then f i else x, by simpa using h0, by simp, fun i hi => ?_⟩
    by_cases hik : i < k
    · have := hf i hik
      simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, ite_true]
      exact this
    · have : i = k := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false, hk]
      exact Or.inr e
  | @stay k u v _ ih =>
    obtain ⟨f, h0, hk, hf⟩ := ih
    refine ⟨fun i => if i ≤ k then f i else v, by simpa using h0, by simp [hk], fun i hi => ?_⟩
    by_cases hik : i < k
    · have := hf i hik
      simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, ite_true]
      exact this
    · have : i = k := by omega
      subst this
      simp [hk]

theorem map {Y : Type*} (e : X ≃ Y) {k : ℕ} {a b : X} (h : HopW w k a b) :
    HopW (fun u v => w (e.symm u) (e.symm v)) k (e a) (e b) := by
  induction h with
  | refl => exact HopW.refl _
  | step _ hx ih => exact ih.step (by simpa using hx)
  | stay _ ih => exact ih.stay

end HopW

namespace V
variable {N p h m : ℕ} {L : ℕ} {M : Fin N → Fin p → Fin (2 ^ L)} {o : Option (Fin N)}

/-- The root of the tree. -/
def root : V N p h m := .t ⟨0, by omega⟩ ⟨0, by simp⟩

/-- Upper bound on the hop distance from a node to the root. -/
def rd (h : ℕ) : V N p h m → ℕ
  | .s => h + 4
  | .v _ => h + 3
  | .a _ => h + 2
  | .c _ _ => h + 1
  | .t _ _ => h
  | .pd _ => h + 5

theorem toRootT : ∀ d (hd : d < h + 1) (r : ℕ) (hr : r < 2 ^ d),
    HopW (wV (h := h) (m := m) (N := N) (p := p) L M o) d (.t ⟨d, hd⟩ ⟨r, hr⟩) root := by
  intro d
  induction d with
  | zero =>
    intro hd r hr
    have : r = 0 := by simpa using hr
    subst this
    exact HopW.refl _
  | succ d ih =>
    intro hd r hr
    have hr2 : r / 2 < 2 ^ d := by
      rw [pow_succ] at hr; omega
    have e : (wV (h := h) (m := m) (N := N) (p := p) L M o (.t ⟨d + 1, hd⟩ ⟨r, hr⟩) (.t ⟨d, by omega⟩ ⟨r / 2, hr2⟩)).isSome := by
      simp [wV]
    have := (HopW.single e).trans (ih (by omega) (r / 2) hr2)
    rwa [Nat.add_comm] at this

theorem toRoot (hp : 0 < p) (hN : 0 < N) :
    ∀ u : V N p h m, HopW (wV L M o) (rd h u) u root := by
  intro u
  have leaf : ∀ k : Fin (2 ^ h), HopW (wV (h := h) (m := m) (N := N) (p := p) L M o) h
      (.t ⟨h, by omega⟩ ⟨k, k.2⟩) root := fun k => toRootT (h := h) (m := m) (N := N) (p := p) (L := L) (M := M) (o := o) h (by omega) k k.2
  have hc : ∀ (j : Fin p) (k : Fin (2 ^ h)), HopW (wV (h := h) (m := m) (N := N) (p := p) L M o) (h + 1) (.c j k) root := by
    intro j k
    have e : (wV (h := h) (m := m) (N := N) (p := p) L M o (.c j k) (.t ⟨h, by omega⟩ ⟨k, k.2⟩)).isSome := by
      simp [wV]
    have := (HopW.single e).trans (leaf k)
    rwa [Nat.add_comm] at this
  have ha : ∀ j : Fin p, HopW (wV (h := h) (m := m) (N := N) (p := p) L M o) (h + 2) (.a j) root := by
    intro j
    have e : (wV (h := h) (m := m) (N := N) (p := p) L M o (.a j) (.c j ⟨0, by simp⟩)).isSome := by simp [wV]
    have := (HopW.single e).trans (hc j ⟨0, by simp⟩)
    rwa [show 1 + (h + 1) = h + 2 by omega] at this
  have hv : ∀ i : Fin N, HopW (wV (h := h) (m := m) (N := N) (p := p) L M o) (h + 3) (.v i) root := by
    intro i
    have e : (wV (h := h) (m := m) (N := N) (p := p) L M o (.v i) (.a ⟨0, hp⟩)).isSome := by simp [wV]
    have := (HopW.single e).trans (ha ⟨0, hp⟩)
    rwa [show 1 + (h + 2) = h + 3 by omega] at this
  have hs : HopW (wV (h := h) (m := m) (N := N) (p := p) L M o) (h + 4) .s root := by
    have e : (wV (h := h) (m := m) (N := N) (p := p) L M o .s (.v ⟨0, hN⟩)).isSome := by simp [wV]
    have := (HopW.single e).trans (hv ⟨0, hN⟩)
    rwa [show 1 + (h + 3) = h + 4 by omega] at this
  rcases u with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q
  · exact hs
  · exact hv i
  · exact ha j
  · exact hc j k
  · exact (toRootT (h := h) (m := m) (N := N) (p := p) (L := L) (M := M) (o := o) d.1 (by omega) r r.2).mono _ (by simp [rd]; omega)
  · have e : (wV (h := h) (m := m) (N := N) (p := p) L M o (.pd q) .s).isSome := by simp [wV]
    have := (HopW.single e).trans hs
    rwa [show 1 + (h + 4) = h + 5 by omega] at this

/-- Every two nodes are at most `2 h + 9` hops apart. -/
theorem hop_all (hp : 0 < p) (hN : 0 < N) (x y : V N p h m) :
    HopW (wV L M o) (2 * h + 9) x y := by
  have hs : ∀ a b, wV (h := h) (m := m) (N := N) (p := p) L M o a b = wV L M o b a := fun a b => wV_symm (h := h) L M o a b
  by_cases hpp : (∃ q, x = .pd q) ∧ (∃ q, y = .pd q)
  · obtain ⟨⟨q, rfl⟩, ⟨q', rfl⟩⟩ := hpp
    have e : (wV (h := h) (m := m) (N := N) (p := p) L M o (.pd q) .s).isSome := by simp [wV]
    have e' : (wV (h := h) (m := m) (N := N) (p := p) L M o .s (.pd q')).isSome := by simp [wV]
    have := (HopW.single e).trans (HopW.single e')
    exact this.mono _ (by omega)
  · have h1 := toRoot (L := L) (M := M) (o := o) hp hN x
    have h2 := (toRoot (L := L) (M := M) (o := o) hp hN y).symm hs
    have := h1.trans h2
    refine this.mono _ ?_
    rcases x with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases y with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
      simp [rd] <;> first | omega | (exfalso; exact hpp ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩)

end V
end Row
