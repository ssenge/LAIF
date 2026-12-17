import Mathlib
/-! Boolean circuits as straight-line programs, and their composition.

A circuit has the two constant wires `false`, `true` (indices 0, 1, free sources), then the input wires,
then one wire per gate. A gate applies an arbitrary binary Boolean function to two earlier wires. The size
is the number of gates. `HasC a b s f`: some valid circuit with `a` inputs, `b` outputs and at most `s`
gates computes `f` on every input of length `a`.
-/
namespace U10C3b

/-- A gate: a binary Boolean function applied to the wires with indices `i` and `j`. -/
structure Gate where
  f : Bool → Bool → Bool
  i : ℕ
  j : ℕ

/-- Append the value of one gate to the list of wire values. -/
def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.f (w.getD g.i false) (w.getD g.j false)]

/-- All wire values after running the gates. -/
def runG (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stepW w

/-- A straight-line circuit: gates and the indices of the output wires. -/
structure Circ where
  gates : List Gate
  out : List ℕ

/-- Number of gates. -/
def Circ.size (C : Circ) : ℕ := C.gates.length

/-- Output values on input `x`. -/
def Circ.eval (C : Circ) (x : List Bool) : List Bool :=
  C.out.map (fun t => (runG C.gates (false :: true :: x)).getD t false)

/-- Every gate reads only wires that exist before it, starting from `L` wires. -/
def GoodGates : List Gate → ℕ → Prop
  | [], _ => True
  | g :: gs, L => g.i < L ∧ g.j < L ∧ GoodGates gs (L + 1)

/-- Validity of a circuit with `a` inputs. -/
def Circ.Valid (C : Circ) (a : ℕ) : Prop :=
  GoodGates C.gates (2 + a) ∧ ∀ t ∈ C.out, t < 2 + a + C.gates.length

/-- `f` is computed on all inputs of length `a` by a valid circuit with `b` outputs and at most `s` gates. -/
def HasC (a b s : ℕ) (f : List Bool → List Bool) : Prop :=
  ∃ C : Circ, C.Valid a ∧ C.size ≤ s ∧ C.out.length = b ∧ ∀ x, x.length = a → C.eval x = f x

lemma runG_append (gs hs : List Gate) (w : List Bool) : runG (gs ++ hs) w = runG hs (runG gs w) := by
  simp [runG, List.foldl_append]

lemma runG_length (gs : List Gate) (w : List Bool) : (runG gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runG]
  | cons g gs ih => simp only [runG, List.foldl_cons] at *; rw [ih]; simp [stepW]; omega

lemma runG_getD_lt (gs : List Gate) (w : List Bool) {t : ℕ} (ht : t < w.length) :
    (runG gs w).getD t false = w.getD t false := by
  induction gs generalizing w with
  | nil => simp [runG]
  | cons g gs ih =>
    simp only [runG, List.foldl_cons] at *
    rw [ih (stepW w g) (by simp [stepW]; omega)]
    simp [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left ht]

lemma getD_app_lt (l m : List Bool) {t : ℕ} (h : t < l.length) :
    (l ++ m).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_len (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

/-- Embedding lemma: gates re-indexed through `φ` compute the same wire values. -/
lemma runG_embed (φ : ℕ → ℕ) (gs : List Gate) (w w' : List Bool) (hg : GoodGates gs w.length)
    (h0 : ∀ t < w.length, φ t < w'.length)
    (h1 : ∀ t < w.length, w'.getD (φ t) false = w.getD t false)
    (h2 : ∀ t, w.length ≤ t → φ t + w.length = t + w'.length) :
    ∀ t < (runG gs w).length,
      (runG (gs.map (fun g => ⟨g.f, φ g.i, φ g.j⟩)) w').getD (φ t) false = (runG gs w).getD t false := by
  induction gs generalizing w w' with
  | nil => simpa [runG] using h1
  | cons g gs ih =>
    obtain ⟨hi, hj, hg'⟩ := hg
    simp only [runG, List.foldl_cons, List.map_cons]
    have hw : (stepW w g).length = w.length + 1 := by simp [stepW]
    have hw' : (stepW w' ⟨g.f, φ g.i, φ g.j⟩).length = w'.length + 1 := by simp [stepW]
    have hv : w'.getD (φ g.i) false = w.getD g.i false := h1 _ hi
    have hv2 : w'.getD (φ g.j) false = w.getD g.j false := h1 _ hj
    refine ih (stepW w g) (stepW w' ⟨g.f, φ g.i, φ g.j⟩) (by rw [hw]; exact hg') ?_ ?_ ?_
    · intro t ht
      rw [hw] at ht; rw [hw']
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · have := h0 t h; omega
      · subst h
        have := h2 w.length le_rfl
        omega
    · intro t ht
      rw [hw] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · have := h1 t h
        have h3 := h0 t h
        simp only [stepW]
        rw [getD_app_lt _ _ h3, getD_app_lt _ _ h, this]
      · subst h
        have := h2 w.length le_rfl
        have e : φ w.length = w'.length := by omega
        simp only [stepW]
        rw [e, getD_app_len, getD_app_len, hv, hv2]
    · intro t ht
      rw [hw] at ht
      have := h2 t (by omega)
      rw [hw, hw']
      omega

lemma GoodGates_append (gs hs : List Gate) (L : ℕ) :
    GoodGates (gs ++ hs) L ↔ GoodGates gs L ∧ GoodGates hs (L + gs.length) := by
  induction gs generalizing L with
  | nil => simp [GoodGates]
  | cons g gs ih =>
    simp only [List.cons_append, GoodGates, ih, List.length_cons]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, c⟩, by rwa [show L + (gs.length + 1) = L + 1 + gs.length by omega]⟩
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, c, by rwa [show L + 1 + gs.length = L + (gs.length + 1) by omega]⟩

/-- Re-index the gates of a circuit through `φ`. -/
def remap (φ : ℕ → ℕ) (gs : List Gate) : List Gate := gs.map (fun g => ⟨g.f, φ g.i, φ g.j⟩)

lemma good_remap (φ : ℕ → ℕ) (gs : List Gate) (L L' : ℕ) (hg : GoodGates gs L)
    (h0 : ∀ t < L, φ t < L') (h2 : ∀ t, L ≤ t → φ t + L = t + L') : GoodGates (remap φ gs) L' := by
  induction gs generalizing L L' with
  | nil => simp [remap, GoodGates]
  | cons g gs ih =>
    obtain ⟨hi, hj, hg'⟩ := hg
    simp only [remap, List.map_cons, GoodGates] at *
    refine ⟨h0 _ hi, h0 _ hj, ?_⟩
    refine ih (L + 1) (L' + 1) hg' ?_ ?_
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · have := h0 t h; omega
      · subst h; have := h2 _ le_rfl; omega
    · intro t ht; have := h2 t (by omega); omega

lemma length_remap (φ : ℕ → ℕ) (gs : List Gate) : (remap φ gs).length = gs.length := by simp [remap]

lemma embed_eval (C : Circ) (b : ℕ) (hC : C.Valid b) (y : List Bool) (hy : y.length = b)
    (φ : ℕ → ℕ) (w' : List Bool)
    (h0 : ∀ t < 2 + b, φ t < w'.length)
    (h1 : ∀ t < 2 + b, w'.getD (φ t) false = (false :: true :: y).getD t false)
    (h2 : ∀ t, 2 + b ≤ t → φ t + (2 + b) = t + w'.length) :
    C.out.map (fun t => (runG (remap φ C.gates) w').getD (φ t) false) = C.eval y := by
  have hl : (false :: true :: y).length = 2 + b := by simp [hy]; omega
  have := runG_embed φ C.gates (false :: true :: y) w' (by rw [hl]; exact hC.1)
    (by rw [hl]; exact h0) (by rw [hl]; exact h1) (by rw [hl]; exact h2)
  unfold Circ.eval
  apply List.map_congr_left
  intro t ht
  have ht' := hC.2 t ht
  exact this t (by rw [runG_length, hl]; omega)

lemma HasC.mono {a b s s' : ℕ} {f : List Bool → List Bool} (h : HasC a b s f) (hs : s ≤ s') :
    HasC a b s' f := by
  obtain ⟨C, hv, hsz, ho, he⟩ := h
  exact ⟨C, hv, hsz.trans hs, ho, he⟩

lemma HasC.congr {a b s : ℕ} {f g : List Bool → List Bool} (h : HasC a b s f)
    (hfg : ∀ x, x.length = a → f x = g x) : HasC a b s g := by
  obtain ⟨C, hv, hsz, ho, he⟩ := h
  exact ⟨C, hv, hsz, ho, fun x hx => by rw [he x hx, hfg x hx]⟩

/-- Rewiring (selection, duplication, constants) is free. Index 0 is the constant `false`, index 1 is `true`,
index `2 + t` is input `t`; we state it on the list `false :: true :: x`. -/
lemma HasC.wire (a : ℕ) (idx : List ℕ) (h : ∀ t ∈ idx, t < 2 + a) :
    HasC a idx.length 0 (fun x => idx.map (fun t => (false :: true :: x).getD t false)) := by
  refine ⟨⟨[], idx⟩, ⟨by simp [GoodGates], by simpa using h⟩, by simp [Circ.size], rfl, ?_⟩
  intro x hx
  simp [Circ.eval, runG]

/-- One gate. -/
lemma HasC.gate (g : Bool → Bool → Bool) :
    HasC 2 1 1 (fun x => [g (x.getD 0 false) (x.getD 1 false)]) := by
  refine ⟨⟨[⟨g, 2, 3⟩], [4]⟩, ⟨by simp [GoodGates], by simp⟩, by simp [Circ.size], rfl, ?_⟩
  intro x hx
  match x, hx with
  | [p, q], _ => simp [Circ.eval, runG, stepW]

/-- Index map used to feed the outputs of `C₁` (with `a` inputs, `b` outputs) into a second circuit. -/
def compMap (a b : ℕ) (C₁ : Circ) (t : ℕ) : ℕ :=
  if t < 2 then t else if t < 2 + b then C₁.out.getD (t - 2) 0 else t + a + C₁.gates.length - b

lemma compMap_lt (a b : ℕ) (C₁ : Circ) (hv : C₁.Valid a) (ho : C₁.out.length = b) {t : ℕ}
    (ht : t < 2 + b) : compMap a b C₁ t < 2 + a + C₁.gates.length := by
  unfold compMap
  split_ifs with h h'
  · omega
  · by_cases hm : t - 2 < C₁.out.length
    · rw [List.getD_eq_getElem _ _ hm]; exact hv.2 _ (List.getElem_mem hm)
    · rw [List.getD_eq_default _ _ (by omega)]; omega

lemma compMap_ge (a b : ℕ) (C₁ : Circ) {t : ℕ} (ht : 2 + b ≤ t) :
    compMap a b C₁ t + (2 + b) = t + (2 + a + C₁.gates.length) := by
  unfold compMap
  split_ifs <;> omega

/-- Sequential composition. -/
lemma HasC.comp {a b c s t : ℕ} {f g : List Bool → List Bool} (hf : HasC a b s f) (hg : HasC b c t g) :
    HasC a c (s + t) (fun x => g (f x)) := by
  obtain ⟨C₁, hv₁, hs₁, ho₁, he₁⟩ := hf
  obtain ⟨C₂, hv₂, hs₂, ho₂, he₂⟩ := hg
  have key : ∀ u, u < 2 + b → compMap a b C₁ u < 2 + a + C₁.gates.length :=
    fun u hu => compMap_lt a b C₁ hv₁ ho₁ hu
  refine ⟨⟨C₁.gates ++ remap (compMap a b C₁) C₂.gates, C₂.out.map (compMap a b C₁)⟩,
    ⟨?_, ?_⟩, ?_, by simpa using ho₂, ?_⟩
  · rw [GoodGates_append]
    exact ⟨hv₁.1, good_remap _ _ _ _ hv₂.1 (fun u hu => key u hu) (fun u hu => compMap_ge a b C₁ hu)⟩
  · intro u hu
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hu
    have h2 := hv₂.2 t' ht'
    simp only [List.length_append, length_remap]
    by_cases h : t' < 2 + b
    · have := key _ h; omega
    · have := compMap_ge a b C₁ (show 2 + b ≤ t' by omega); omega
  · simp only [Circ.size, List.length_append, length_remap] at *; omega
  · intro x hx
    have hy : (C₁.eval x).length = b := by simp [Circ.eval, ho₁]
    show _ = g (f x)
    have hlen : (runG C₁.gates (false :: true :: x)).length = 2 + a + C₁.gates.length := by
      rw [runG_length]; simp [hx]; omega
    have := embed_eval C₂ b hv₂ (C₁.eval x) hy (compMap a b C₁) (runG C₁.gates (false :: true :: x))
      (by intro u hu; rw [hlen]; exact key u hu)
      (by
        intro u hu
        by_cases h : u < 2
        · have e : compMap a b C₁ u = u := by simp [compMap, h]
          rw [e, runG_getD_lt _ _ (by simp [hx]; omega)]
          interval_cases u <;> simp
        · have hm : u - 2 < C₁.out.length := by omega
          have h' : u < 2 + b := hu
          have e1 : compMap a b C₁ u = C₁.out.getD (u - 2) 0 := by simp [compMap, h, h']
          have e2 : (false :: true :: C₁.eval x).getD u false = (C₁.eval x).getD (u - 2) false := by
            obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
            simp
          rw [e1, e2]
          simp only [Circ.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
          rw [List.getElem?_eq_getElem hm]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm])
      (by intro u hu; rw [hlen]; have := compMap_ge a b C₁ hu; omega)
    rw [← he₁ x hx, ← he₂ _ hy, ← this]
    simp only [Circ.eval, List.map_map, runG_append]
    rfl

lemma getD_cons2 (x : List Bool) {u : ℕ} (h : 2 ≤ u) :
    (false :: true :: x).getD u false = x.getD (u - 2) false := by
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
  simp

/-- Parallel composition on disjoint input blocks. -/
lemma HasC.par {a b a' b' s s' : ℕ} {f g : List Bool → List Bool} (hf : HasC a b s f)
    (hg : HasC a' b' s' g) :
    HasC (a + a') (b + b') (s + s') (fun x => f (x.take a) ++ g (x.drop a)) := by
  obtain ⟨C₁, hv₁, hs₁, ho₁, he₁⟩ := hf
  obtain ⟨C₂, hv₂, hs₂, ho₂, he₂⟩ := hg
  let φ₁ : ℕ → ℕ := fun t => if t < 2 + a then t else t + a'
  let φ₂ : ℕ → ℕ := fun t => if t < 2 then t else if t < 2 + a' then t + a else t + a + C₁.gates.length
  refine ⟨⟨remap φ₁ C₁.gates ++ remap φ₂ C₂.gates, C₁.out.map φ₁ ++ C₂.out.map φ₂⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [GoodGates_append]
    refine ⟨good_remap φ₁ _ _ _ hv₁.1 ?_ ?_, good_remap φ₂ _ _ _ hv₂.1 ?_ ?_⟩
    · intro u hu; simp only [φ₁]; split_ifs <;> omega
    · intro u hu; simp only [φ₁]; split_ifs <;> omega
    · intro u hu; simp only [φ₂, length_remap]; split_ifs <;> omega
    · intro u hu; simp only [φ₂, length_remap]; split_ifs <;> omega
  · intro u hu
    simp only [List.mem_append, List.mem_map] at hu
    simp only [List.length_append, length_remap]
    rcases hu with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · have := hv₁.2 t' ht'; simp only [φ₁]; split_ifs <;> omega
    · have := hv₂.2 t' ht'; simp only [φ₂]; split_ifs <;> omega
  · simp only [Circ.size, List.length_append, length_remap] at *; omega
  · simp [ho₁, ho₂]
  · intro x hx
    have hx1 : (x.take a).length = a := by rw [List.length_take]; omega
    have hx2 : (x.drop a).length = a' := by simp [hx]
    have hl0 : (false :: true :: x).length = 2 + a + a' := by simp [hx]; omega
    set w0 := false :: true :: x with hw0
    set w1 := runG (remap φ₁ C₁.gates) w0 with hw1
    have hl1 : w1.length = 2 + a + a' + C₁.gates.length := by
      rw [hw1, runG_length, hl0, length_remap]
    have e1 := embed_eval C₁ a hv₁ (x.take a) hx1 φ₁ w0
      (by intro u hu; simp only [φ₁]; split_ifs <;> omega)
      (by
        intro u hu
        have : φ₁ u = u := by simp [φ₁, hu]
        rw [this]
        by_cases h : u < 2
        · interval_cases u <;> simp [hw0]
        · rw [hw0, getD_cons2 _ (by omega), getD_cons2 _ (by omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
          rw [if_pos (by omega)])
      (by intro u hu; simp only [φ₁]; split_ifs <;> omega)
    have e2 := embed_eval C₂ a' hv₂ (x.drop a) hx2 φ₂ w1
      (by intro u hu; rw [hl1]; simp only [φ₂]; split_ifs <;> omega)
      (by
        intro u hu
        by_cases h : u < 2
        · have : φ₂ u = u := by simp only [φ₂]; rw [if_pos h]
          rw [this, hw1, runG_getD_lt _ _ (by omega)]
          interval_cases u <;> simp [hw0]
        · have : φ₂ u = u + a := by simp only [φ₂]; rw [if_neg h, if_pos hu]
          rw [this, hw1, runG_getD_lt _ _ (by omega), hw0, getD_cons2 _ (by omega),
            getD_cons2 _ (by omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          congr 2; omega)
      (by intro u hu; rw [hl1]; simp only [φ₂]; split_ifs <;> omega)
    show _ = f (x.take a) ++ g (x.drop a)
    rw [← he₁ _ hx1, ← he₂ _ hx2, ← e1, ← e2]
    simp only [Circ.eval, List.map_append, List.map_map, runG_append]
    congr 1
    · apply List.map_congr_left
      intro t ht
      have := hv₁.2 t ht
      simp only [Function.comp]
      rw [runG_getD_lt _ _ (by rw [hl1]; simp only [φ₁]; split_ifs <;> omega)]

/-- The same input feeds two circuits. -/
lemma HasC.fan {a b b' s s' : ℕ} {f g : List Bool → List Bool} (hf : HasC a b s f)
    (hg : HasC a b' s' g) : HasC a (b + b') (s + s') (fun x => f x ++ g x) := by
  have hdup : HasC a (a + a) 0 (fun x => x ++ x) := by
    have h := HasC.wire a (((List.range a).map (· + 2)) ++ ((List.range a).map (· + 2))) (by
      intro t ht; simp at ht; omega)
    have hlen : (((List.range a).map (· + 2)) ++ ((List.range a).map (· + 2))).length = a + a := by simp
    rw [hlen] at h
    refine h.congr ?_
    intro x hx
    have : ((List.range a).map (· + 2)).map (fun t => (false :: true :: x).getD t false) = x := by
      apply List.ext_getElem
      · simp [hx]
      · intro i h1 h2
        simp at h1
        simp [List.getD_eq_getElem?_getD, h1, hx]
    rw [List.map_append, this]
  have := hdup.comp (hf.par hg)
  refine (this.congr ?_).mono (by omega)
  intro x hx
  simp [hx]

/-- Identity on `a` wires costs nothing. -/
lemma HasC.id (a : ℕ) : HasC a a 0 (fun x => x) := by
  have h := HasC.wire a ((List.range a).map (· + 2)) (by intro t ht; simp at ht; omega)
  rw [show ((List.range a).map (· + 2)).length = a by simp] at h
  refine h.congr ?_
  intro x hx
  apply List.ext_getElem
  · simp [hx]
  · intro i h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, h1, hx]
