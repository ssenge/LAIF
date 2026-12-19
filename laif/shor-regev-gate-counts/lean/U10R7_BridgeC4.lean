import U10R0_Iface
import U10T1_Init

/-!
# Bridge from gate-list circuits (`T1Circ`) to graph circuits (`U10C4.H1`)

Every well-formed gate-list circuit `C : U10T1.Circuit (2 * n)` with fan-out at most 2 translates
directly into a graph circuit `M : U10C4.Circuit (Fin n ⊕ Fin n) (Fin C.size)` of the same size
satisfying `M.FanLE 2 2`.  Absorbing the constant factor and the change of logarithm base into
`(log₂ n)^(ε / 2)` yields `U10C4.H1` from `T1Circ`.
-/

namespace U10R7

open U10T1 U10R Filter

lemma wires_getD_gate (xs : List Bool) (gs : List Gate) (h : GWF xs.length gs)
    (i : ℕ) (hi : i < gs.length) :
    (wires xs gs).getD (xs.length + i) false = (gs[i]).eval (wires xs gs) := by
  induction gs using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton gs g ih =>
    have hgs : GWF xs.length gs := fun j hj s hs =>
      h j (by simp; omega) s (by simpa [List.getElem_append_left hj] using hs)
    have hgl : (wires xs gs).length = xs.length + gs.length := wires_length xs gs
    rw [wires_concat]
    by_cases hilt : i < gs.length
    · have hget : (gs ++ [g])[i] = gs[i] := List.getElem_append_left hilt
      rw [hget]
      have hsrc : ∀ s ∈ (gs[i]).srcs, s < (wires xs gs).length := fun s hs => by
        have := hgs i hilt s hs; omega
      rw [Gate.eval_append_left _ _ _ hsrc]
      have hlt : xs.length + i < (wires xs gs).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih hgs hilt
    · have hieq : i = gs.length := by simp at hi; omega
      subst hieq
      have hget : (gs ++ [g])[gs.length] = g := by simp
      rw [hget]
      have hsrc : ∀ s ∈ g.srcs, s < (wires xs gs).length := fun s hs => by
        have := h gs.length (by simp) s (by simpa using hs); omega
      rw [Gate.eval_append_left _ _ _ hsrc]
      rw [show xs.length + gs.length = (wires xs gs).length by omega]
      simp [List.getD_eq_getElem?_getD]

lemma sum_fin_list {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f l[i.1]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simpa using Fin.sum_univ_succ (fun i : Fin (a :: l).length => f (a :: l)[i.1])

section GraphTranslate

variable {n : ℕ}

/-- Map a wire index `u < 2 * n + s` to the corresponding node in `(Fin n ⊕ Fin n) ⊕ Fin s`. -/
def nodeOf (hn : 0 < n) (s u : ℕ) : (Fin n ⊕ Fin n) ⊕ Fin s :=
  if h1 : u < n then Sum.inl (Sum.inl ⟨u, h1⟩)
  else if h2 : u < 2 * n then Sum.inl (Sum.inr ⟨u - n, by omega⟩)
  else if h3 : u < 2 * n + s then Sum.inr ⟨u - 2 * n, by omega⟩
  else Sum.inl (Sum.inl ⟨0, hn⟩)

/-- Wire index of a node in `(Fin n ⊕ Fin n) ⊕ Fin s`. -/
def idxOf {s : ℕ} : (Fin n ⊕ Fin n) ⊕ Fin s → ℕ
  | Sum.inl (Sum.inl i) => i.1
  | Sum.inl (Sum.inr i) => n + i.1
  | Sum.inr g => 2 * n + g.1

lemma idxOf_lt {s : ℕ} (v : (Fin n ⊕ Fin n) ⊕ Fin s) : idxOf v < 2 * n + s := by
  rcases v with (i | i) | g
  · have := i.2; simp only [idxOf]; omega
  · have := i.2; simp only [idxOf]; omega
  · have := g.2; simp only [idxOf]; omega

lemma idxOf_nodeOf (hn : 0 < n) (s : ℕ) {u : ℕ} (hu : u < 2 * n + s) :
    idxOf (nodeOf hn s u) = u := by
  unfold nodeOf
  split_ifs <;> simp only [idxOf] <;> omega

lemma nodeOf_idxOf (hn : 0 < n) (s : ℕ) (v : (Fin n ⊕ Fin n) ⊕ Fin s) :
    nodeOf hn s (idxOf v) = v := by
  rcases v with (i | i) | g
  · have hi := i.2
    simp [idxOf, nodeOf, hi]
  · have hi := i.2
    have h1 : ¬ n + i.1 < n := by omega
    have h2 : n + i.1 < 2 * n := by omega
    simp [idxOf, nodeOf, h1, h2]
  · have hg := g.2
    have h1 : ¬ 2 * n + g.1 < n := by omega
    have h2 : ¬ 2 * n + g.1 < 2 * n := by omega
    have h3 : 2 * n + g.1 < 2 * n + s := by omega
    simp [idxOf, nodeOf, h1, h2, h3]

lemma cnt_map_nodeOf (hn : 0 < n) (s : ℕ) (v : (Fin n ⊕ Fin n) ⊕ Fin s) (l : List ℕ)
    (hl : ∀ u ∈ l, u < 2 * n + s) :
    U10C4.cnt v (l.map (nodeOf hn s)) = l.count (idxOf v) := by
  induction l with
  | nil => simp [U10C4.cnt]
  | cons a l ih =>
    have ha : a < 2 * n + s := hl a (by simp)
    have htl : ∀ u ∈ l, u < 2 * n + s := fun u hu => hl u (by simp [hu])
    have heq : (nodeOf hn s a = v) ↔ (a = idxOf v) := by
      constructor
      · intro h; rw [← h, idxOf_nodeOf hn s ha]
      · intro h; rw [h, nodeOf_idxOf hn s v]
    simp only [List.map_cons, U10C4.cnt, List.countP_cons, List.count_cons, beq_iff_eq] at ih ⊢
    rw [ih htl]
    by_cases h : a = idxOf v
    · rw [h, nodeOf_idxOf hn s v]; simp
    · have h' : nodeOf hn s a ≠ v := fun e => h (heq.mp e)
      simp [h, h', Ne.symm h]

/-- Boolean function associated to a `U10T1.Gate` taking the list of its predecessor values. -/
def gateFn : Gate → List Bool → Bool
  | .const b, _ => b
  | .un f _, bs => f (bs.getD 0 false)
  | .bin f _ _, bs => f (bs.getD 0 false) (bs.getD 1 false)

lemma gateFn_map (g : Gate) (w : List Bool) :
    gateFn g (g.srcs.map (fun u => w.getD u false)) = g.eval w := by
  cases g <;> simp [gateFn, Gate.srcs, Gate.eval]

/-- Translate a well-formed gate-list circuit to a `U10C4.Circuit`. -/
def toGraphCircuit (hn : 0 < n) (C : Circuit (2 * n)) (hWF : C.WF) :
    U10C4.Circuit (Fin n ⊕ Fin n) (Fin C.size) where
  pred g := (C.gates[g.1]).srcs.map (nodeOf hn C.size)
  fn g := gateFn (C.gates[g.1])
  rank g := g.1 + 1
  rank_lt g u hu := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have hlt : t < 2 * n + g.1 := hWF.1 g.1 g.2 t ht
    unfold nodeOf
    split_ifs with h1 h2 h3
    · simp
    · simp
    · simp; omega
    · simp

lemma toGraphCircuit_fanLE (hn : 0 < n) (C : Circuit (2 * n)) (hWF : C.WF) (hFO : FanOut2 C) :
    (toGraphCircuit hn C hWF).FanLE 2 2 := by
  refine ⟨?_, ?_⟩
  · intro g
    change ((C.gates[g.1]).srcs.map (nodeOf hn C.size)).length ≤ 2
    rw [List.length_map]
    cases C.gates[g.1] <;> simp [Gate.srcs]
  · intro v
    change (∑ g : Fin C.size, U10C4.cnt v ((C.gates[g.1]).srcs.map (nodeOf hn C.size))) ≤ 2
    have h1 : (∑ g : Fin C.size, U10C4.cnt v ((C.gates[g.1]).srcs.map (nodeOf hn C.size))) =
        ∑ g : Fin C.size, (C.gates[g.1]).srcs.count (idxOf v) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      exact cnt_map_nodeOf hn C.size v _ (fun u hu => by
        have hg : g.1 < C.gates.length := g.2
        have := hWF.1 g.1 hg u hu
        show u < 2 * n + C.gates.length
        omega)
    have h2 : (∑ g : Fin C.size, (C.gates[g.1]).srcs.count (idxOf v)) =
        (C.gates.map (fun gt => gt.srcs.count (idxOf v))).sum :=
      sum_fin_list C.gates (fun gt => gt.srcs.count (idxOf v))
    rw [h1, h2]
    have htr := hFO (idxOf v)
    unfold tr srcCount at htr
    omega

lemma natOf_eq_bitsVal (a : Fin n → Bool) (x : ℕ → Bool) (off : ℕ)
    (hx : ∀ i : Fin n, x (off + i.1) = a i) :
    natOf x off n = U10C4.bitsVal a := by
  unfold natOf U10C4.bitsVal
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i]
  cases a i <;> simp

lemma toGraphCircuit_computesMul (hn : 0 < n) (C : Circuit (2 * n)) (hWF : C.WF)
    (hComp : ComputesFn n mulFn C) :
    U10C4.ComputesMul (toGraphCircuit hn C hWF)
      (fun i : Fin (2 * n) => nodeOf hn C.size (C.outs.getD i.1 0)) := by
  intro a b
  let x : ℕ → Bool := fun k =>
    if h1 : k < n then a ⟨k, h1⟩ else if h2 : k < 2 * n then b ⟨k - n, by omega⟩ else false
  let xs : List Bool := (List.range (2 * n)).map x
  have hxsl : xs.length = 2 * n := by simp [xs]
  let w : List Bool := wires xs C.gates
  let f : (Fin n ⊕ Fin n) ⊕ Fin C.size → Bool := fun v => w.getD (idxOf v) false
  have hEval : (toGraphCircuit hn C hWF).Eval (Sum.elim a b) f := by
    refine ⟨?_, ?_⟩
    · intro i
      rcases i with i | i
      · have hi := i.2
        change w.getD i.1 false = a i
        rw [wires_getD_lt xs C.gates (by omega)]
        simp [xs, List.getD_eq_getElem?_getD, show i.1 < 2 * n by omega, x, hi]
      · have hi := i.2
        change w.getD (n + i.1) false = b i
        rw [wires_getD_lt xs C.gates (by omega)]
        have h1 : ¬ n + i.1 < n := by omega
        have h2 : n + i.1 < 2 * n := by omega
        simp [xs, List.getD_eq_getElem?_getD, h2, x, h1]
    · intro g
      change w.getD (2 * n + g.1) false =
        gateFn (C.gates[g.1]) (((C.gates[g.1]).srcs.map (nodeOf hn C.size)).map f)
      have hGWF : GWF xs.length C.gates := by rw [hxsl]; exact hWF.1
      have hgate : w.getD (2 * n + g.1) false = (C.gates[g.1]).eval w := by
        have h' := wires_getD_gate xs C.gates hGWF g.1 g.2
        rwa [hxsl] at h'
      rw [hgate, List.map_map]
      have hmap : (C.gates[g.1]).srcs.map (f ∘ nodeOf hn C.size) =
          (C.gates[g.1]).srcs.map (fun u => w.getD u false) := by
        apply List.map_congr_left
        intro u hu
        have hg : g.1 < C.gates.length := g.2
        have hlt : u < 2 * n + C.size := by
          have := hWF.1 g.1 hg u hu
          show u < 2 * n + C.gates.length
          omega
        simp [f, idxOf_nodeOf hn C.size hlt]
      rw [hmap, gateFn_map]
  have hval : (toGraphCircuit hn C hWF).val (Sum.elim a b) = f :=
    (U10C4.Circuit.eval_eq_val _ hEval).symm
  have ha : natOf x 0 n = U10C4.bitsVal a :=
    natOf_eq_bitsVal a x 0 (fun i => by simp [x, i.2])
  have hb : natOf x n n = U10C4.bitsVal b :=
    natOf_eq_bitsVal b x n (fun i => by
      have h1 : ¬ n + i.1 < n := by omega
      have h2 : n + i.1 < 2 * n := by have := i.2; omega
      simp [x, h1, h2])
  have hbit : ∀ i : Fin (2 * n),
      (toGraphCircuit hn C hWF).val (Sum.elim a b) (nodeOf hn C.size (C.outs.getD i.1 0)) =
        (U10C4.bitsVal a * U10C4.bitsVal b).testBit i.1 := by
    intro i
    have hi : i.1 < C.outs.length := by rw [hComp.1]; exact i.2
    have ho_mem : C.outs.getD i.1 0 ∈ C.outs := getD_mem hi
    have ho_lt : C.outs.getD i.1 0 < 2 * n + C.size := hWF.2 _ ho_mem
    rw [hval]
    change w.getD (idxOf (nodeOf hn C.size (C.outs.getD i.1 0))) false = _
    rw [idxOf_nodeOf hn C.size ho_lt]
    have hev : (C.eval xs).getD i.1 false = mulFn n x i.1 := by
      rw [hComp.2 x]
      simp [List.getD_eq_getElem?_getD, i.2]
    have hce : (C.eval xs).getD i.1 false = w.getD (C.outs.getD i.1 0) false := by
      unfold Circuit.eval
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, w]
    rw [← hce, hev, mulFn, ha, hb]
  have hprod_lt : U10C4.bitsVal a * U10C4.bitsVal b < 2 ^ (2 * n) := by
    have h1 := U10C4.bitsVal_lt a
    have h2 := U10C4.bitsVal_lt b
    calc U10C4.bitsVal a * U10C4.bitsVal b < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 2 * n
  · have h1 := U10C4.testBit_bitsVal
      (fun i : Fin (2 * n) => (toGraphCircuit hn C hWF).val (Sum.elim a b)
        (nodeOf hn C.size (C.outs.getD i.1 0))) ⟨k, hk⟩
    rw [h1, hbit ⟨k, hk⟩]
  · have hlt1 : U10C4.bitsVal (fun i : Fin (2 * n) => (toGraphCircuit hn C hWF).val (Sum.elim a b)
        (nodeOf hn C.size (C.outs.getD i.1 0))) < 2 ^ (2 * n) := U10C4.bitsVal_lt _
    have hpow : 2 ^ (2 * n) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt1 hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hprod_lt hpow)]

end GraphTranslate

/-- Bridge from `T1Circ` (gate-list model) to `U10C4.H1` (graph-circuit model). -/
theorem h1_of_t1circ (h : T1Circ) : U10C4.H1 := by
  intro ε hε
  obtain ⟨K, N, hN⟩ := h (ε / 2) (by linarith)
  have hlogb_atTop : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := by
    have := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    simpa [Function.comp, Real.logb] using this
  have hrpow_atTop : Tendsto (fun n : ℕ => (Real.logb 2 (n : ℝ)) ^ (ε / 2)) atTop atTop :=
    (_root_.tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp hlogb_atTop
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (hrpow_atTop.eventually_ge_atTop (max K 0 * (Real.log 2) ^ (1 / 2 + ε / 2)))
  refine ⟨max (max N N1) 3, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := by omega
  obtain ⟨C, hWF, hFO, hComp, hSz⟩ := hN n hnN
  refine ⟨Fin C.size, inferInstance, inferInstance, toGraphCircuit hn_pos C hWF,
    fun i => nodeOf hn_pos C.size (C.outs.getD i.1 0),
    toGraphCircuit_computesMul hn_pos C hWF hComp,
    toGraphCircuit_fanLE hn_pos C hWF hFO, ?_⟩
  have hMsize : (toGraphCircuit hn_pos C hWF).size = C.size := by
    simp [U10C4.Circuit.size]
  rw [hMsize]
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlognpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogbpos : 0 < Real.logb 2 n := div_pos hlognpos hlog2pos
  have hlog_eq : Real.log n = Real.log 2 * Real.logb 2 n := by
    rw [Real.logb]; field_simp
  have hrpow_mul : Real.log n ^ (1 / 2 + ε / 2) =
      Real.log 2 ^ (1 / 2 + ε / 2) * Real.logb 2 n ^ (1 / 2 + ε / 2) := by
    rw [hlog_eq, Real.mul_rpow hlog2pos.le hlogbpos.le]
  have hrpow_add : Real.logb 2 n ^ (1 / 2 + ε) =
      Real.logb 2 n ^ (1 / 2 + ε / 2) * Real.logb 2 n ^ (ε / 2) := by
    rw [← Real.rpow_add hlogbpos]; congr 1; ring
  have hbound : max K 0 * Real.log 2 ^ (1 / 2 + ε / 2) ≤ Real.logb 2 n ^ (ε / 2) := hN1 n hnN1
  have hbase : 0 ≤ (n : ℝ) * Real.log n ^ (1 / 2 + ε / 2) := by positivity
  have hlb_nonneg : 0 ≤ (n : ℝ) * Real.logb 2 n ^ (1 / 2 + ε / 2) := by positivity
  calc (C.size : ℝ) ≤ K * n * Real.log n ^ (1 / 2 + ε / 2) := hSz
    _ = K * ((n : ℝ) * Real.log n ^ (1 / 2 + ε / 2)) := by ring
    _ ≤ max K 0 * ((n : ℝ) * Real.log n ^ (1 / 2 + ε / 2)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hbase
    _ = (max K 0 * Real.log 2 ^ (1 / 2 + ε / 2)) * ((n : ℝ) * Real.logb 2 n ^ (1 / 2 + ε / 2)) := by
        rw [hrpow_mul]; ring
    _ ≤ Real.logb 2 n ^ (ε / 2) * ((n : ℝ) * Real.logb 2 n ^ (1 / 2 + ε / 2)) :=
        mul_le_mul_of_nonneg_right hbound hlb_nonneg
    _ = (n : ℝ) * Real.logb 2 n ^ (1 / 2 + ε) := by rw [hrpow_add]; ring

end U10R7
