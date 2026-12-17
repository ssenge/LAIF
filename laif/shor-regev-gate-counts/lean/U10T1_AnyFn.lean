import U10T1_Circuit

/-!
# Every function of `b` bits has a circuit of at most `5 * 2^b - 4` gates

Shannon expansion on the first variable: `g = (¬z ∧ g₀) ∨ (z ∧ g₁)`.
-/

namespace U10T1

lemma getD_mem {l : List ℕ} {s : ℕ} (h : s < l.length) : l.getD s 0 ∈ l := by
  have : l.getD s 0 = l[s] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rw [this]; exact List.getElem_mem h

lemma GWF_inst {k off : ℕ} {D : List Gate} {ins : List ℕ} (hk : ins.length = k)
    (hD : GWF k D) (hins : ∀ j ∈ ins, j < off) : GWF off (inst D ins off) := by
  intro i hi s hs
  simp only [inst, List.getElem_map] at hs
  have hi' : i < D.length := by simpa [inst_length] using hi
  have hs' : ∃ t ∈ (D[i]).srcs, s = instMap ins off t := by
    cases h : D[i] with
    | const b => simp [h, Gate.remap, Gate.srcs] at hs
    | un f a => 
      simp only [h, Gate.remap, Gate.srcs, List.mem_singleton] at hs
      exact ⟨a, by simp [Gate.srcs], hs⟩
    | bin f a b =>
      simp only [h, Gate.remap, Gate.srcs, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with hs | hs
      · exact ⟨a, by simp [Gate.srcs], hs⟩
      · exact ⟨b, by simp [Gate.srcs], hs⟩
  obtain ⟨t, ht, rfl⟩ := hs'
  have := hD i hi' t ht
  unfold instMap
  split_ifs with h
  · have := hins _ (getD_mem h)
    omega
  · omega

theorem any_fn : ∀ (b : ℕ) (f : List Bool → Bool), ∃ C : Circuit b, C.WF ∧
    C.size + 4 ≤ 5 * 2 ^ b ∧ C.outs.length = 1 ∧ ∀ x : List Bool, x.length = b → C.eval x = [f x] := by
  intro b
  induction b with
  | zero =>
    intro f
    refine ⟨⟨[.const (f [])], [0]⟩, ⟨?_, ?_⟩, by simp [Circuit.size], rfl, ?_⟩
    · intro i hi s hs; simp [Gate.srcs] at hs
    · simp
    · intro x hx
      have : x = [] := List.length_eq_zero_iff.mp hx
      subst this
      simp [Circuit.eval, wires, Gate.eval]
  | succ b ih =>
    intro f
    obtain ⟨C0, hC0, hs0, ho0, hv0⟩ := ih (fun x' => f (false :: x'))
    obtain ⟨C1, hC1, hs1, ho1, hv1⟩ := ih (fun x' => f (true :: x'))
    obtain ⟨o0, ho0'⟩ := List.length_eq_one_iff.mp ho0
    obtain ⟨o1, ho1'⟩ := List.length_eq_one_iff.mp ho1
    set ins : List ℕ := (List.range b).map (· + 1) with hins
    have hinsl : ins.length = b := by simp [hins]
    have hinsb : ∀ j ∈ ins, j < b + 1 := by intro j hj; simp [hins] at hj; omega
    set s0 := C0.size with hs0def
    set s1 := C1.size with hs1def
    set p0 := instMap ins (b + 1) o0 with hp0
    set p1 := instMap ins (b + 1 + s0) o1 with hp1
    set L := b + 1 + s0 + s1 with hL
    let G1 := inst C0.gates ins (b + 1)
    let G2 := inst C1.gates ins (b + 1 + s0)
    let G3 : List Gate := [.un (fun a => !a) 0, .bin (· && ·) L p0, .bin (· && ·) 0 p1,
      .bin (· || ·) (L + 1) (L + 2)]
    have hG1l : G1.length = s0 := by simp [G1, inst_length, hs0def, Circuit.size]
    have hG2l : G2.length = s1 := by simp [G2, inst_length, hs1def, Circuit.size]
    have hp0lt : p0 < b + 1 + s0 := by
      have := hC0.2 o0 (by simp [ho0'])
      simp only [hp0, instMap]; split_ifs with h
      · have := hinsb _ (getD_mem (by omega)); omega
      · simp [Circuit.size] at *; omega
    have hp1lt : p1 < b + 1 + s0 + s1 := by
      have := hC1.2 o1 (by simp [ho1'])
      simp only [hp1, instMap]; split_ifs with h
      · have := hinsb _ (getD_mem (by omega)); omega
      · simp [Circuit.size] at *; omega
    refine ⟨⟨G1 ++ G2 ++ G3, [L + 3]⟩, ⟨?_, ?_⟩, ?_, rfl, ?_⟩
    · -- well-formedness
      have w1 : GWF (b + 1) G1 := GWF_inst (by simpa using hinsl.trans (by rfl)) hC0.1 hinsb
      have w2 : GWF (b + 1 + s0) G2 :=
        GWF_inst hinsl hC1.1 (fun j hj => by have := hinsb j hj; omega)
      have w3 : GWF (b + 1 + s0 + s1) G3 := by
        intro i hi s hs
        simp only [G3, List.length_cons, List.length_nil] at hi
        interval_cases i <;> simp [G3, Gate.srcs] at hs <;> omega
      have := GWF_append (GWF_append w1 (by simpa [hG1l] using w2)) (by simpa [List.length_append, hG1l, hG2l, Nat.add_assoc] using w3)
      exact this
    · simp only [List.mem_singleton, forall_eq]
      have : G3.length = 4 := rfl
      simp only [List.length_append, hG1l, hG2l, this, hL]; omega
    · show (G1 ++ G2 ++ G3).length + 4 ≤ _
      have : G3.length = 4 := rfl
      simp only [List.length_append, hG1l, hG2l, this]
      have h2 : 5 * 2 ^ (b + 1) = 2 * (5 * 2 ^ b) := by ring
      omega
    · intro x hx
      obtain ⟨z, x', rfl⟩ : ∃ z x', x = z :: x' := by
        cases x with
        | nil => simp at hx
        | cons z x' => exact ⟨z, x', rfl⟩
      have hx' : x'.length = b := by simpa using hx
      have hv : ins.map (fun j => (z :: x').getD j false) = x' := by
        apply List.ext_getElem
        · simp [hinsl, hx']
        · intro i h1 h2
          have hib : i < b := by simpa [hinsl] using h1
          simp [hins, List.getD_eq_getElem?_getD, hx', hib]
      have hlen1 : (z :: x').length = b + 1 := hx
      have hW1len : (wires (z :: x') G1).length = b + 1 + s0 := by
        rw [wires_length, hG1l, hlen1]
      -- first call
      obtain ⟨hW1, hO1⟩ := call_spec C0 hC0 (z :: x') ins hinsl (by
        intro j hj; have := hinsb j hj; omega)
      rw [hv, hv0 x' hx', ho0', hlen1] at hO1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hO1
      -- second call
      have hv2 : ins.map (fun j => (wires (z :: x') G1).getD j false) = x' := by
        refine Eq.trans (List.map_congr_left (fun j hj => ?_)) hv
        exact wires_getD_lt (z :: x') G1 (i := j) (by have := hinsb j hj; omega)
      obtain ⟨hW2, hO2⟩ := call_spec C1 hC1 (wires (z :: x') G1) ins hinsl (by
        intro j hj; have := hinsb j hj; omega)
      rw [hv2, hv1 x' hx', ho1', hW1len] at hO2
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hO2
      set W1 := wires (z :: x') G1 with hW1def
      set W2 := wires W1 G2 with hW2def
      have hW2len : W2.length = L := by
        rw [hW2def, wires_length, hW1len, hG2l, hL]
      have hz2 : W2.getD 0 false = z := by
        rw [hW2def, wires_getD_lt W1 G2 (i := 0) (by omega), hW1def,
          wires_getD_lt (z :: x') G1 (i := 0) (by simp)]
        simp
      have hq0 : W2.getD p0 false = f (false :: x') := by
        rw [hW2def, wires_getD_lt W1 G2 (i := p0) (by omega)]; exact hO1
      have hq1 : W2.getD p1 false = f (true :: x') := hO2
      unfold Circuit.eval
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rw [wires_append, wires_append]
      show (wires W2 G3).getD (L + 3) false = f (z :: x')
      simp only [wires, G3, List.foldl_cons, List.foldl_nil, Gate.eval]
      simp only [List.getD_eq_getElem?_getD] at hz2 hq0 hq1 ⊢
      have hp0L : p0 < L := by omega
      have hp1L : p1 < L := by omega
      have h0L : 0 < L := by omega
      simp [List.getElem?_append, hW2len, hz2, hq0, hq1, hp0L, hp1L, h0L]
      have e0 : W2[0]'(by omega) = z := by
        simpa [List.getElem?_eq_getElem (show 0 < W2.length by omega)] using hz2
      have e1 : W2[p0]'(by omega) = f (false :: x') := by
        simpa [List.getElem?_eq_getElem (show p0 < W2.length by omega)] using hq0
      have e2 : W2[p1]'(by omega) = f (true :: x') := by
        simpa [List.getElem?_eq_getElem (show p1 < W2.length by omega)] using hq1
      rw [e0, e1, e2]
      cases z <;> simp

end U10T1
