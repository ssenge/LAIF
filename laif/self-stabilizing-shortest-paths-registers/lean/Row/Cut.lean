import Mathlib
import Row.Dist

/-!
# The one-way cut (Lemma 2)

`inB t a`: `a` is a path node `c j k` with `k ≥ t`, or a tree node whose leaf interval reaches `t` or beyond (the
interval of `t d r` is `[r 2^(h-d), (r+1) 2^(h-d) - 1]`). Every edge from outside `B t` into `B (t + 1)` is a tree edge
from a left child to its parent; the child is `bndV t d`, the left child of the depth-`d` ancestor of leaf `t`.
-/

namespace Row
namespace V
variable {N p h m : ℕ} {L : ℕ}

def inB (t : ℕ) : V N p h m → Prop
  | .c _ k => t ≤ k.val
  | .t d r => t < (r.val + 1) * 2 ^ (h - d.val)
  | _ => False

/-- The boundary node of round `t` at depth `r`: the left child of the depth-`r` ancestor of leaf `t`. -/
def bndV (t : ℕ) (r : Fin h) : Option (V N p h m) :=
  if hh : 2 * (t / 2 ^ (h - r.val)) < 2 ^ (r.val + 1) then
    some (.t ⟨r.val + 1, by omega⟩ ⟨2 * (t / 2 ^ (h - r.val)), hh⟩) else none

theorem t_eq {d d' : Fin (h + 1)} {r : Fin (2 ^ d.val)} {r' : Fin (2 ^ d'.val)} (hd : d.val = d'.val)
    (hr : r.val = r'.val) : (V.t d r : V N p h m) = .t d' r' := by
  obtain ⟨d, _⟩ := d
  obtain ⟨d', _⟩ := d'
  simp only at hd
  subst hd
  congr
  exact Fin.ext hr

theorem inB_mono (t : ℕ) {a : V N p h m} (ha : inB (t + 1) a) : inB t a := by
  rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> simp only [inB] at ha ⊢ <;> omega

theorem nbr_V (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) (t : ℕ) {a b : V N p h m}
    (ha : inB (t + 1) a) (hb : (wV L M o a b).isSome) :
    inB t b ∨ ∃ r : Fin h, bndV t r = some b := by
  rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q
  · simp [inB] at ha
  · simp [inB] at ha
  · simp [inB] at ha
  · simp only [inB] at ha
    rcases b with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;> try (simp [wV] at hb; done)
    · simp [wV] at hb
      obtain ⟨_, hk⟩ := hb
      rw [hk] at ha
      simp at ha
    · by_cases hP : j = j' ∧ (k.val + 1 = k'.val ∨ k'.val + 1 = k.val)
      · left; simp only [inB]; omega
      · simp [wV, hP] at hb
    · by_cases hP : d'.val = h ∧ r'.val = k.val
      · left
        simp only [inB]
        have : h - d'.val = 0 := by omega
        rw [this]; simp; omega
      · simp [wV, hP] at hb
  · simp only [inB] at ha
    rcases b with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;> try (simp [wV] at hb; done)
    · by_cases hP : d.val = h ∧ r.val = k'.val
      · left
        simp only [inB]
        have : h - d.val = 0 := by omega
        rw [this] at ha; simp at ha; omega
      · simp [wV, hP] at hb
    · by_cases hP : (d'.val = d.val + 1 ∧ r'.val / 2 = r.val) ∨ (d.val = d'.val + 1 ∧ r.val / 2 = r'.val)
      · rcases hP with ⟨hd1, hr1⟩ | ⟨hd1, hr1⟩
        · -- b is a child of a
          have hdh : d'.val ≤ h := by omega
          obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ (h - d'.val) := ⟨_, rfl⟩
          have hx : 2 ^ (h - d.val) = y * 2 := by
            rw [hy, ← pow_succ]; congr 1; omega
          rw [hx] at ha
          have hr2 : r'.val = 2 * r.val ∨ r'.val = 2 * r.val + 1 := by omega
          rcases hr2 with hr2 | hr2
          · by_cases hlt : t < (2 * r.val + 1) * y
            · left; simp only [inB]; rw [← hy, hr2]; omega
            · right
              refine ⟨⟨d.val, by omega⟩, ?_⟩
              have hdiv : t / 2 ^ (h - d.val) = r.val := by
                rw [hx]
                apply Nat.div_eq_of_lt_le
                · nlinarith
                · nlinarith
              have hh : 2 * (t / 2 ^ (h - d.val)) < 2 ^ (d.val + 1) := by
                rw [hdiv, pow_succ]
                have := r.2
                omega
              simp only [bndV, dif_pos hh]
              congr 1
              exact t_eq (by simp; omega) (by simp [hdiv]; omega)
          · left; simp only [inB]; rw [← hy, hr2]; nlinarith
        · -- b is the parent of a
          left
          simp only [inB]
          obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ (h - d.val) := ⟨_, rfl⟩
          have hx2 : 2 ^ (h - d'.val) = x * 2 := by
            rw [hx, ← pow_succ]; congr 1; omega
          rw [hx2]
          rw [← hx] at ha
          have h1 : r.val + 1 ≤ (r'.val + 1) * 2 := by omega
          nlinarith [Nat.mul_le_mul_right x h1]
      · simp [wV, hP] at hb
  · simp [inB] at ha

theorem inp_V (M M' : Fin N → Fin p → Fin (2 ^ L)) (o o' : Option (Fin N)) {a : V N p h m}
    (ha : inB 0 a) (b : V N p h m) : wV L M o a b = wV L M' o' a b := by
  rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> simp [inB] at ha <;>
    rcases b with _ | i' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;> simp [wV]

end V
end Row
