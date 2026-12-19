import U10R0_Iface
import U10R7_StepSim

/-!
# Translation from straight-line gate lists to stack-based circuits (`ShorB.Ins`)

Every well-formed gate-list circuit `C : U10T1.Circuit m` with `o` outputs compiles to a valid
stack circuit `c : List ShorB.Ins` on `m` input wires of size at most `3 * C.size + o` whose first
`o` output wires agree with `C.eval`.  This discharges `U10C2.T1Stmt` from `T1Circ` and also
shows that valid `ShorB.Ins` multiplication circuits exist for every bit width `n`.
-/

namespace U10R7

open U10T1 U10R ShorB

/-! ### Stack-length tracking and elementary permutations -/

/-- Output stack length of a circuit starting from `n` wires. -/
def outLenC : List Ins → ℕ → ℕ
  | [], n => n
  | i :: c, n => outLenC c (i.outLen n)

lemma outLenC_append (c d : List Ins) (n : ℕ) :
    outLenC (c ++ d) n = outLenC d (outLenC c n) := by
  induction c generalizing n with
  | nil => rfl
  | cons i c ih => simp [outLenC, ih]

lemma validC_append {c d : List Ins} {n : ℕ} (hc : ValidC c n) (hd : ValidC d (outLenC c n)) :
    ValidC (c ++ d) n := by
  induction c generalizing n with
  | nil => exact hd
  | cons i c ih => exact ⟨hc.1, ih hc.2 hd⟩

/-- Transposition of indices `0` and `a`. -/
def swapFn (a i : ℕ) : ℕ :=
  if i = 0 then a else if i = a then 0 else i

lemma swapFn_invol (a i : ℕ) : swapFn a (swapFn a i) = i := by
  unfold swapFn
  split_ifs <;> omega

lemma swapFn_injective (a : ℕ) : Function.Injective (swapFn a) :=
  Function.LeftInverse.injective (swapFn_invol a)

lemma swapFn_lt {L a i : ℕ} (ha : a < L) (hi : i < L) : swapFn a i < L := by
  unfold swapFn; split_ifs <;> omega

/-- Permutation list of length `L` swapping positions `0` and `a`. -/
def swap0 (L a : ℕ) : List ℕ := (List.range L).map (swapFn a)

lemma swap0_length (L a : ℕ) : (swap0 L a).length = L := by simp [swap0]

lemma swap0_perm {L a : ℕ} (ha : a < L) : (swap0 L a).Perm (List.range L) := by
  have hnd : (swap0 L a).Nodup := List.nodup_range.map (swapFn_injective a)
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
  intro x
  simp only [swap0, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact swapFn_lt ha hi
  · intro hx; exact ⟨swapFn a x, swapFn_lt ha hx, swapFn_invol a x⟩

/-- Extend a permutation on `k` elements to `k + 1` elements fixing index `0`. -/
def shiftTail (ix : List ℕ) : List ℕ := 0 :: ix.map (· + 1)

lemma shiftTail_length (ix : List ℕ) : (shiftTail ix).length = ix.length + 1 := by
  simp [shiftTail]

lemma shiftTail_perm {ix : List ℕ} (hp : ix.Perm (List.range ix.length)) :
    (shiftTail ix).Perm (List.range (ix.length + 1)) := by
  rw [List.range_succ_eq_map]
  exact List.Perm.cons 0 (hp.map (· + 1))

/-- Cyclic permutation moving position `0` to the end of a list of length `L + 1`. -/
def rotEnd (L : ℕ) : List ℕ := (List.range L).map (· + 1) ++ [0]

lemma rotEnd_length (L : ℕ) : (rotEnd L).length = L + 1 := by simp [rotEnd]

lemma rotEnd_perm (L : ℕ) : (rotEnd L).Perm (List.range (L + 1)) := by
  rw [List.range_succ_eq_map]
  unfold rotEnd
  exact List.perm_append_singleton 0 _

/-- Copy wire `a` (with `a < L`) onto the top of a stack of length `L`, leaving the stack intact. -/
def copyToTop (L a : ℕ) : List Ins :=
  [.wire (swap0 L a), .cp, .wire (shiftTail (swap0 L a))]

lemma copyToTop_size (L a : ℕ) : sizeC (copyToTop L a) = 1 := by
  simp [copyToTop, sizeC, Ins.cost]

lemma copyToTop_outLen (L a : ℕ) : outLenC (copyToTop L a) L = L + 1 := by
  simp [copyToTop, outLenC, Ins.outLen]

lemma copyToTop_valid {L a : ℕ} (ha : a < L) : ValidC (copyToTop L a) L := by
  refine ⟨⟨by simp [swap0_length], ?_⟩, ?_,
    ⟨by simp [shiftTail_length, swap0_length, Ins.outLen], ?_⟩, trivial⟩
  · rw [swap0_length]; exact swap0_perm ha
  · simp only [Ins.ok, Ins.outLen]; omega
  · rw [shiftTail_length, swap0_length]
    have hp : (swap0 L a).Perm (List.range (swap0 L a).length) := by
      rw [swap0_length]; exact swap0_perm ha
    have hst := shiftTail_perm hp
    rwa [swap0_length] at hst

lemma wire_full (ix : List ℕ) (w : List Bool) (h : ix.length = w.length) :
    Ins.step (Ins.wire ix) w = ix.map (fun i => w.getD i false) := by
  simp [Ins.step, h]

lemma copyToTop_run {L a : ℕ} (ha : a < L) (w : List Bool) (hw : w.length = L) :
    runC (copyToTop L a) w = w.getD a false :: w := by
  set u := (swap0 L a).map (fun i => w.getD i false) with hu
  have hul : u.length = L := by simp [hu, swap0_length]
  have hu0 : u = w.getD a false :: u.tail := by
    cases h : u with
    | nil => simp [h] at hul; omega
    | cons b t =>
      have hb : b = w.getD a false := by
        have h0 : 0 < u.length := by omega
        have e1 : u[0]'h0 = b := by simp [h]
        have e2 : u[0]'h0 = w.getD a false := by
          simp [hu, swap0, swapFn]
        exact e1.symm.trans e2
      simp [hb]
  have h1 : Ins.step (Ins.wire (swap0 L a)) w = u := wire_full _ _ (by rw [swap0_length, hw])
  have h2 : Ins.step Ins.cp u = w.getD a false :: u := by
    conv_lhs => rw [hu0]
    simp only [Ins.step]
    rw [← hu0]
  have h3 : Ins.step (Ins.wire (shiftTail (swap0 L a))) (w.getD a false :: u) =
      w.getD a false :: w := by
    rw [wire_full _ _ (by simp [shiftTail_length, swap0_length, hul])]
    simp only [shiftTail, List.map_cons, List.getD_cons_zero, List.map_map, Function.comp_def,
      List.getD_cons_succ]
    congr 1
    apply List.ext_getElem
    · simp [swap0_length, hw]
    · intro i h1' h2'
      have hi : i < L := by omega
      have hsi : swapFn a i < L := swapFn_lt ha hi
      rw [List.getElem_map]
      simp only [swap0, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [hu, swap0, List.getElem_map, List.getElem_range, swapFn_invol]
      rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [copyToTop, runC, List.foldl_cons, List.foldl_nil, h1, h2, h3]

lemma rotEnd_valid (L : ℕ) : ValidC [.wire (rotEnd L)] (L + 1) := by
  refine ⟨⟨by simp [rotEnd_length], ?_⟩, trivial⟩
  rw [rotEnd_length]; exact rotEnd_perm L

lemma rotEnd_run (b : Bool) (w : List Bool) :
    Ins.step (Ins.wire (rotEnd w.length)) (b :: w) = w ++ [b] := by
  rw [wire_full _ _ (by simp [rotEnd_length])]
  simp only [rotEnd, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

/-! ### Compiling gates, gate lists and output selections -/

/-- Compile one gate of `U10T1.Gate` at ambient wire count `L`. -/
def compileGate (L : ℕ) : Gate → List Ins
  | .const b => [.cst b, .wire (rotEnd L)]
  | .un f a => copyToTop L a ++ [.g1 f, .wire (rotEnd L)]
  | .bin f a b =>
      copyToTop L a ++ copyToTop (L + 1) (b + 1) ++ [.g2 (fun y x => f x y), .wire (rotEnd L)]

lemma compileGate_size (L : ℕ) (g : Gate) : sizeC (compileGate L g) ≤ 3 := by
  cases g with
  | const b => simp [compileGate, sizeC, Ins.cost]
  | un f a =>
    rw [compileGate, sizeC_append, copyToTop_size]
    simp [sizeC, Ins.cost]
  | bin f a b =>
    rw [compileGate, sizeC_append, sizeC_append, copyToTop_size, copyToTop_size]
    simp [sizeC, Ins.cost]

lemma compileGate_outLen (L : ℕ) (g : Gate) : outLenC (compileGate L g) L = L + 1 := by
  cases g <;> simp [compileGate, outLenC_append, copyToTop_outLen, outLenC, Ins.outLen]

lemma compileGate_valid (L : ℕ) (g : Gate) (hg : ∀ s ∈ g.srcs, s < L) :
    ValidC (compileGate L g) L := by
  cases g with
  | const b =>
    refine ⟨trivial, ?_⟩
    exact rotEnd_valid L
  | un f a =>
    have ha : a < L := hg a (by simp [Gate.srcs])
    refine validC_append (copyToTop_valid ha) ?_
    rw [copyToTop_outLen]
    refine ⟨by simp only [Ins.ok]; omega, ?_⟩
    simpa [Ins.outLen] using rotEnd_valid L
  | bin f a b =>
    have ha : a < L := hg a (by simp [Gate.srcs])
    have hb : b < L := hg b (by simp [Gate.srcs])
    refine validC_append (validC_append (copyToTop_valid ha) ?_) ?_
    · rw [copyToTop_outLen]; exact copyToTop_valid (by omega)
    · rw [outLenC_append, copyToTop_outLen, copyToTop_outLen]
      refine ⟨by simp only [Ins.ok]; omega, ?_⟩
      simpa [Ins.outLen] using rotEnd_valid L

lemma compileGate_run (L : ℕ) (g : Gate) (hg : ∀ s ∈ g.srcs, s < L) (w : List Bool)
    (hw : w.length = L) :
    runC (compileGate L g) w = w ++ [g.eval w] := by
  cases g with
  | const b =>
    rw [compileGate, runC, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    change Ins.step (.wire (rotEnd L)) (b :: w) = w ++ [b]
    rw [← hw]; exact rotEnd_run b w
  | un f a =>
    have ha : a < L := hg a (by simp [Gate.srcs])
    rw [compileGate, runC_append, copyToTop_run ha w hw]
    rw [runC, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    change Ins.step (.wire (rotEnd L)) (f (w.getD a false) :: w) = w ++ [f (w.getD a false)]
    rw [← hw]; exact rotEnd_run _ w
  | bin f a b =>
    have ha : a < L := hg a (by simp [Gate.srcs])
    have hb : b < L := hg b (by simp [Gate.srcs])
    rw [compileGate, runC_append, runC_append, copyToTop_run ha w hw,
      copyToTop_run (by omega) (w.getD a false :: w) (by simp [hw])]
    simp only [List.getD_cons_succ]
    rw [runC, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    change Ins.step (.wire (rotEnd L)) (f (w.getD a false) (w.getD b false) :: w) =
      w ++ [f (w.getD a false) (w.getD b false)]
    rw [← hw]; exact rotEnd_run _ w

/-- Compile a gate list starting at ambient wire count `L`. -/
def compileGates (L : ℕ) : List Gate → List Ins
  | [] => []
  | g :: gs => compileGate L g ++ compileGates (L + 1) gs

lemma compileGates_size (L : ℕ) (gs : List Gate) :
    sizeC (compileGates L gs) ≤ 3 * gs.length := by
  induction gs generalizing L with
  | nil => simp [compileGates, sizeC]
  | cons g gs ih =>
    rw [compileGates, sizeC_append]
    have h1 := compileGate_size L g
    have h2 := ih (L + 1)
    simp only [List.length_cons]; omega

lemma compileGates_outLen (L : ℕ) (gs : List Gate) :
    outLenC (compileGates L gs) L = L + gs.length := by
  induction gs generalizing L with
  | nil => simp [compileGates, outLenC]
  | cons g gs ih =>
    rw [compileGates, outLenC_append, compileGate_outLen, ih]
    simp only [List.length_cons]; omega

lemma compileGates_valid (L : ℕ) (gs : List Gate) (h : GWF L gs) :
    ValidC (compileGates L gs) L := by
  induction gs generalizing L with
  | nil => trivial
  | cons g gs ih =>
    have hg : ∀ s ∈ g.srcs, s < L := fun s hs => by
      simpa using h 0 (by simp) s hs
    have hgs : GWF (L + 1) gs := fun i hi s hs => by
      have := h (i + 1) (by simp; omega) s (by simpa using hs)
      omega
    rw [compileGates]
    refine validC_append (compileGate_valid L g hg) ?_
    rw [compileGate_outLen]
    exact ih (L + 1) hgs

lemma compileGates_run (L : ℕ) (gs : List Gate) (h : GWF L gs) (w : List Bool)
    (hw : w.length = L) :
    runC (compileGates L gs) w = wires w gs := by
  induction gs generalizing L w with
  | nil => simp [compileGates, runC, wires_nil]
  | cons g gs ih =>
    have hg : ∀ s ∈ g.srcs, s < L := fun s hs => by
      simpa using h 0 (by simp) s hs
    have hgs : GWF (L + 1) gs := fun i hi s hs => by
      have := h (i + 1) (by simp; omega) s (by simpa using hs)
      omega
    rw [compileGates, runC_append, compileGate_run L g hg w hw]
    exact ih (L + 1) hgs (w ++ [g.eval w]) (by simp [hw])

/-- Prepend the output wires `outs` onto the top of a stack of length `L`. -/
def pushOuts (L : ℕ) : List ℕ → List Ins
  | [] => []
  | o :: os => pushOuts L os ++ copyToTop (L + os.length) (os.length + o)

lemma pushOuts_size (L : ℕ) (outs : List ℕ) : sizeC (pushOuts L outs) = outs.length := by
  induction outs with
  | nil => simp [pushOuts, sizeC]
  | cons o os ih =>
    rw [pushOuts, sizeC_append, ih, copyToTop_size]
    simp

lemma pushOuts_outLen (L : ℕ) (outs : List ℕ) : outLenC (pushOuts L outs) L = L + outs.length := by
  induction outs with
  | nil => simp [pushOuts, outLenC]
  | cons o os ih =>
    rw [pushOuts, outLenC_append, ih, copyToTop_outLen]
    simp only [List.length_cons]; omega

lemma pushOuts_valid (L : ℕ) (outs : List ℕ) (ho : ∀ o ∈ outs, o < L) :
    ValidC (pushOuts L outs) L := by
  induction outs with
  | nil => trivial
  | cons o os ih =>
    rw [pushOuts]
    refine validC_append (ih (fun t ht => ho t (by simp [ht]))) ?_
    rw [pushOuts_outLen]
    have hlt : o < L := ho o (by simp)
    exact copyToTop_valid (by omega)

lemma pushOuts_run (L : ℕ) (outs : List ℕ) (ho : ∀ o ∈ outs, o < L) (w : List Bool)
    (hw : w.length = L) :
    runC (pushOuts L outs) w = outs.map (fun o => w.getD o false) ++ w := by
  induction outs with
  | nil => simp [pushOuts, runC]
  | cons o os ih =>
    have hlt : o < L := ho o (by simp)
    rw [pushOuts, runC_append, ih (fun t ht => ho t (by simp [ht]))]
    have hlen : (os.map (fun t => w.getD t false) ++ w).length = L + os.length := by
      simp [hw]; omega
    rw [copyToTop_run (by omega) _ hlen]
    have hget : (os.map (fun t => w.getD t false) ++ w).getD (os.length + o) false = w.getD o false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp [List.getD_eq_getElem?_getD]
    rw [hget]
    rfl

/-- Full compilation of a `U10T1.Circuit m` into a `List ShorB.Ins`. -/
def compileCircuit {m : ℕ} (C : Circuit m) : List Ins :=
  compileGates m C.gates ++ pushOuts (m + C.gates.length) C.outs

lemma compileCircuit_valid {m : ℕ} (C : Circuit m) (hC : C.WF) :
    ValidC (compileCircuit C) m := by
  unfold compileCircuit
  refine validC_append (compileGates_valid m C.gates hC.1) ?_
  rw [compileGates_outLen]
  exact pushOuts_valid _ _ hC.2

lemma compileCircuit_size {m : ℕ} (C : Circuit m) :
    sizeC (compileCircuit C) ≤ 3 * C.size + C.outs.length := by
  unfold compileCircuit
  rw [sizeC_append, pushOuts_size]
  have := compileGates_size m C.gates
  simpa [Circuit.size] using Nat.add_le_add_right this C.outs.length

lemma compileCircuit_run {m : ℕ} (C : Circuit m) (hC : C.WF) (xs : List Bool)
    (hxs : xs.length = m) :
    (runC (compileCircuit C) xs).take C.outs.length = C.eval xs := by
  unfold compileCircuit
  rw [runC_append, compileGates_run m C.gates hC.1 xs hxs,
    pushOuts_run _ _ hC.2 _ (by rw [wires_length, hxs])]
  rw [List.take_left' (by simp)]
  rfl

/-! ### Bit-encoding equivalence and the bridge to `U10C2.T1Stmt` -/

lemma natOf_testBit (m n : ℕ) (hm : m < 2 ^ n) :
    (∑ k ∈ Finset.range n, if m.testBit k then 2 ^ k else 0) = m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hdiv : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have h1 : (∑ k ∈ Finset.range n, if m.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * (m / 2) := by
      have heq : (∑ k ∈ Finset.range n, if m.testBit (k + 1) then 2 ^ (k + 1) else 0) =
          2 * ∑ k ∈ Finset.range n, if (m / 2).testBit k then 2 ^ k else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.testBit_succ]
        split_ifs <;> simp [pow_succ']
      rw [heq, ih (m / 2) hdiv]
    rw [h1]
    have h0 : (if m.testBit 0 then 2 ^ 0 else 0) = m % 2 := by
      rw [Nat.testBit_zero]
      by_cases hodd : m % 2 = 1
      · simp [hodd]
      · have : m % 2 = 0 := by omega
        simp [this]
    rw [h0]
    omega

lemma computesMul_of_computesFn {n : ℕ} (C : Circuit (2 * n)) (hWF : C.WF)
    (hComp : ComputesFn n mulFn C) : ComputesMul n (compileCircuit C) := by
  intro x y hx hy
  let z : ℕ → Bool := fun k => if k < n then x.testBit k else y.testBit (k - n)
  have hbits : bits n x ++ bits n y = (List.range (2 * n)).map z := by
    apply List.ext_getElem
    · simp [bits]; omega
    · intro i h1 h2
      have hi : i < 2 * n := by simpa using h2
      by_cases hin : i < n
      · rw [List.getElem_append_left (by simp [bits]; omega)]
        simp [bits, z, hin]
      · rw [List.getElem_append_right (by simp [bits]; omega)]
        simp [bits, z, hin]
  have hx_nat : natOf z 0 n = x := by
    unfold natOf
    have : (∑ k ∈ Finset.range n, if z (0 + k) then 2 ^ k else 0) =
        ∑ k ∈ Finset.range n, if x.testBit k then 2 ^ k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      simp [z, hk']
    rw [this, natOf_testBit x n hx]
  have hy_nat : natOf z n n = y := by
    unfold natOf
    have : (∑ k ∈ Finset.range n, if z (n + k) then 2 ^ k else 0) =
        ∑ k ∈ Finset.range n, if y.testBit k then 2 ^ k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have : ¬ (n + k < n) := by omega
      simp [z, this]
    rw [this, natOf_testBit y n hy]
  have htake := compileCircuit_run C hWF (bits n x ++ bits n y) (by simp [bits]; omega)
  rw [hComp.1] at htake
  rw [htake, hbits, hComp.2 z]
  unfold bits mulFn
  apply List.map_congr_left
  intro k _
  rw [hx_nat, hy_nat]

/-- Bridge from `T1Circ` (gate-list model) to `U10C2.T1Stmt` (stack instruction model). -/
theorem t1stmt_of_t1circ (h : T1Circ) : U10C2.T1Stmt := by
  intro ε hε
  obtain ⟨K, N, hN⟩ := h ε hε
  refine ⟨3 * max K 0 + 2, max N 3, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨C, hWF, _, hComp, hSz⟩ := hN n hnN
  refine ⟨compileCircuit C, compileCircuit_valid C hWF, computesMul_of_computesFn C hWF hComp, ?_⟩
  have hsz_nat : sizeC (compileCircuit C) ≤ 3 * C.size + 2 * n := by
    have := compileCircuit_size C
    rwa [hComp.1] at this
  have hsz_r : (sizeC (compileCircuit C) : ℝ) ≤ 3 * (C.size : ℝ) + 2 * n := by
    exact_mod_cast hsz_nat
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog1 : 1 ≤ Real.log n := ShorC.one_le_log_of_three hn3r
  have h1rpow : 1 ≤ Real.log n ^ (1 / 2 + ε) := Real.one_le_rpow hlog1 (by linarith)
  have hbase : 0 ≤ (n : ℝ) * Real.log n ^ (1 / 2 + ε) :=
    mul_nonneg (Nat.cast_nonneg n) (by linarith)
  have hK : (C.size : ℝ) ≤ max K 0 * n * Real.log n ^ (1 / 2 + ε) := by
    calc (C.size : ℝ) ≤ K * n * Real.log n ^ (1 / 2 + ε) := hSz
      _ = K * ((n : ℝ) * Real.log n ^ (1 / 2 + ε)) := by ring
      _ ≤ max K 0 * ((n : ℝ) * Real.log n ^ (1 / 2 + ε)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hbase
      _ = max K 0 * n * Real.log n ^ (1 / 2 + ε) := by ring
  have h2n : 2 * (n : ℝ) ≤ 2 * n * Real.log n ^ (1 / 2 + ε) := by nlinarith
  have heq : (3 * max K 0 + 2) * (n : ℝ) * Real.log n ^ (1 / 2 + ε) =
      3 * (max K 0 * n * Real.log n ^ (1 / 2 + ε)) + 2 * n * Real.log n ^ (1 / 2 + ε) := by ring
  linarith

/-- For every bit width `n`, there exists a valid `ShorB.Ins` circuit computing `n`-bit
multiplication. -/
theorem exists_mul_circuit (n : ℕ) :
    ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c := by
  let fs : List (List Bool → Bool) :=
    (List.range (2 * n)).map fun k xs => mulFn n (fun j => xs.getD j false) k
  obtain ⟨C, hWF, _, hOut, hEv⟩ := multi_fn (2 * n) fs
  have hComp : ComputesFn n mulFn C := by
    refine ⟨by simpa [fs] using hOut, fun x => ?_⟩
    rw [hEv _ (by simp)]
    simp only [fs, List.map_map]
    apply List.map_congr_left
    intro k _
    show mulFn n (fun j => ((List.range (2 * n)).map x).getD j false) k = mulFn n x k
    unfold mulFn natOf
    have h1 : (∑ j ∈ Finset.range n,
        if ((List.range (2 * n)).map x).getD (0 + j) false then 2 ^ j else 0) =
        ∑ j ∈ Finset.range n, if x (0 + j) then 2 ^ j else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < 2 * n := by have := Finset.mem_range.mp hj; omega
      simp [List.getD_eq_getElem?_getD, hj']
    have h2 : (∑ j ∈ Finset.range n,
        if ((List.range (2 * n)).map x).getD (n + j) false then 2 ^ j else 0) =
        ∑ j ∈ Finset.range n, if x (n + j) then 2 ^ j else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : n + j < 2 * n := by have := Finset.mem_range.mp hj; omega
      simp [List.getD_eq_getElem?_getD, hj']
    rw [h1, h2]
  exact ⟨compileCircuit C, compileCircuit_valid C hWF, computesMul_of_computesFn C hWF hComp⟩

end U10R7
