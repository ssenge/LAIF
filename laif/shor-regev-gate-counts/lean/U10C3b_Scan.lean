import Mathlib
import U10C3b_Bits
/-! Universal circuits, parallel families, carry scans, adders. -/
namespace U10C3b

/-- Rewiring with an explicit output length. -/
lemma HasC.wire' (a b : ℕ) (idx : List ℕ) (hb : idx.length = b) (h : ∀ t ∈ idx, t < 2 + a) :
    HasC a b 0 (fun x => idx.map (fun t => (false :: true :: x).getD t false)) := by
  subst hb; exact HasC.wire a idx h

lemma getD_cons2' (x : List Bool) (t : ℕ) : (false :: true :: x).getD (t + 2) false = x.getD t false := by
  simp

/-- Reading the wires `off + 2 ..` of the input gives back a slice of the input. -/
lemma sel_eval (x : List Bool) (off len : ℕ) (h : off + len ≤ x.length) :
    ((List.range len).map (· + 2 + off)).map (fun t => (false :: true :: x).getD t false)
      = (x.drop off).take len := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < len := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    have e : i + 2 + off = (i + off) + 2 := by omega
    rw [e, getD_cons2']
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i + off < x.length by omega)]
    congr 1; omega

/-- Multiplexer on `[v0, v1, c]`: output `v1` if `c` else `v0`; three gates. -/
lemma HasC.mux3 : HasC 3 1 3 (fun l => [if l.getD 2 false then l.getD 1 false else l.getD 0 false]) := by
  refine ⟨⟨[⟨fun p q => p && q, 4, 3⟩, ⟨fun p q => !p && q, 4, 2⟩, ⟨fun p q => p || q, 5, 6⟩], [7]⟩,
    ⟨by simp [GoodGates], by simp⟩, by simp [Circ.size], rfl, ?_⟩
  intro x hx
  match x, hx with
  | [p, q, r], _ => cases p <;> cases q <;> cases r <;> simp [Circ.eval, runG, stepW]

/-- Every Boolean function of `a` bits has a circuit with at most `3 * 2^a - 3` gates. -/
lemma HasC.univ1 (a : ℕ) (f : List Bool → Bool) : HasC a 1 (3 * 2 ^ a - 3) (fun x => [f x]) := by
  induction a generalizing f with
  | zero =>
    have h := HasC.wire 0 [if f [] then 1 else 0] (by intro t ht; simp at ht; split_ifs at ht <;> omega)
    refine (h.mono (by simp)).congr ?_
    intro x hx
    have : x = [] := List.length_eq_zero_iff.mp hx
    subst this
    cases hf : f [] <;> simp [hf]
  | succ a ih =>
    have hA := HasC.wire' (a + 1) (a + a + 1) ((List.range a).map (· + 2 + 1) ++ (List.range a).map (· + 2 + 1) ++ [2])
      (by simp; omega) (by intro t ht; simp at ht; omega)
    have hB := ((ih (fun t => f (false :: t))).par (ih (fun t => f (true :: t)))).par (HasC.id 1)
    have hC := hA.comp hB |>.comp HasC.mux3
    refine (hC.mono ?_).congr ?_
    · have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      simp only [pow_succ]
      omega
    · intro x hx
      match x, hx with
      | c :: t, hx =>
        have ht : t.length = a := by simpa using hx
        have e1 : ((List.range a).map (· + 2 + 1) ++ (List.range a).map (· + 2 + 1) ++ [2]).map
            (fun u => (false :: true :: c :: t).getD u false) = t ++ t ++ [c] := by
          have h1 := sel_eval (c :: t) 1 a (by simp [ht]; omega)
          simp only [List.drop_succ_cons, List.drop_zero] at h1
          rw [List.map_append, List.map_append, h1, List.take_of_length_le (by simp [ht])]
          simp
        simp only [e1]
        have e3 : (t ++ t ++ [c]).take (a + a) = t ++ t := by
          rw [show a + a = (t ++ t).length by simp [ht], List.take_left' rfl]
        have e4 : (t ++ t ++ [c]).drop (a + a) = [c] := by
          rw [show a + a = (t ++ t).length by simp [ht], List.drop_left' rfl]
        rw [e3, e4]
        have e5 : (t ++ t).take a = t := by
          rw [show a = t.length by omega, List.take_left' rfl]
        have e6 : (t ++ t).drop a = t := by
          rw [show a = t.length by omega, List.drop_left' rfl]
        rw [e5, e6]
        cases c <;> simp

/-- Every function `{0,1}^a → {0,1}^b` has a circuit with at most `b * (3 * 2^a)` gates. -/
lemma HasC.univ (a b : ℕ) (f : List Bool → List Bool) (hf : ∀ x, x.length = a → (f x).length = b) :
    HasC a b (b * (3 * 2 ^ a)) f := by
  induction b generalizing f with
  | zero =>
    have h := HasC.wire' a 0 [] rfl (by simp)
    refine (h.mono (by simp)).congr ?_
    intro x hx
    have := hf x hx
    simp at this
    simp [this]
  | succ b ih =>
    have h1 := HasC.univ1 a (fun x => (f x).getD 0 false)
    have h2 := ih (fun x => (f x).drop 1) (by intro x hx; simp [hf x hx])
    have h := h1.fan h2
    rw [show b + 1 = 1 + b by omega]
    refine (h.mono ?_).congr ?_
    · have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have : 3 * 2 ^ a - 3 ≤ 3 * 2 ^ a := Nat.sub_le _ _
      nlinarith
    · intro x hx
      have hl := hf x hx
      match hfx : f x, hl with
      | v :: vs, hl => simp [hfx, List.getD_eq_getElem?_getD]

/-- A family of circuits applied to consecutive blocks of the input. -/
def chunkMap (F : ℕ → List Bool → List Bool) (a : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | d + 1, x => F 0 (x.take a) ++ chunkMap (fun i => F (i + 1)) a d (x.drop a)

lemma HasC.parFam (a b s d : ℕ) (F : ℕ → List Bool → List Bool) (hF : ∀ i < d, HasC a b s (F i)) :
    HasC (d * a) (d * b) (d * s) (chunkMap F a d) := by
  induction d generalizing F with
  | zero => simpa [chunkMap] using HasC.wire' 0 0 [] rfl (by simp)
  | succ d ih =>
    have h := (hF 0 (by omega)).par (ih (fun i => F (i + 1)) (fun i hi => hF (i + 1) (by omega)))
    have e1 : (d + 1) * a = a + d * a := by ring
    have e2 : (d + 1) * b = b + d * b := by ring
    have e3 : (d + 1) * s = s + d * s := by ring
    rw [e1, e2, e3]
    exact h

end U10C3b
