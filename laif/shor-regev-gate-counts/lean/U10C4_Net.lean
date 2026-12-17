import Mathlib
import ShorE
import U10C4_Circuit
import U10C4_Decoder
import U10C4_Compose
import U10C4_Mult
import U10C4_Shift
import U10C4_Flow
import U10C4_Code

/-!
# The network of a shift circuit

From a multiplier circuit with fan-in and fan-out at most two, the composed shift circuit and a
shift `e` that places at least half of the pairs `(x_j, y_{j+e})` at distance at least
`(1/2) log_4 n`, we build the undirected network of the wire graph, a code of rate one and the
flow bound.
-/

set_option linter.unusedSectionVars false

namespace U10C4
namespace Net

open Finset Classical
open ShorE (ballR FarApart ball_half)

section Averaging
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Averaging over the shifts: if the output nodes `y` are pairwise distinct and every ball of
radius `d` has at most `n/2` vertices, some shift `l` puts at least `n/2` of the pairs
`(x j, y (pair l j))` at distance at least `d`. -/
theorem exists_far_shift' {K : Type} (n : ℕ) (hn : 0 < n) (x : Fin n → V) (y : K → V)
    (hy : Function.Injective y) (pair : Fin n → Fin n → K) (hp : ∀ j, Function.Injective fun l => pair l j) (d : ℝ)
    (hball : ∀ v, 2 * (ballR G v d).card ≤ n) :
    ∃ l : Fin n, (n : ℝ) / 2 ≤
      ((univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card : ℝ) := by
  -- close pairs
  have hnot : ∀ l j, ¬ FarApart G d (x j) (y (pair l j)) ↔ y (pair l j) ∈ ballR G (x j) d := by
    intro l j
    simp only [mem_filter, mem_univ, true_and, FarApart, not_forall, not_le, ballR]
  let C : Fin n → Finset (Fin n) := fun l =>
    univ.filter fun j => y (pair l j) ∈ ballR G (x j) d
  -- total count of close pairs
  have htot : ∑ l, (C l).card ≤ n * (n / 2) := by
    have : ∑ l, (C l).card = ∑ j : Fin n, (univ.filter fun l => y (pair l j) ∈ ballR G (x j) d).card := by
      simp only [C, card_filter]
      exact sum_comm
    rw [this]
    have hj : ∀ j : Fin n, (univ.filter fun l => y (pair l j) ∈ ballR G (x j) d).card ≤ n / 2 := by
      intro j
      have hinj : Function.Injective fun l => y (pair l j) := hy.comp (hp j)
      have : (univ.filter fun l => y (pair l j) ∈ ballR G (x j) d).card ≤ (ballR G (x j) d).card := by
        refine card_le_card_of_injOn (fun l => y (pair l j)) (fun l hl => ?_) (hinj.injOn)
        exact (mem_filter.1 hl).2
      have := hball (x j)
      omega
    calc ∑ j : Fin n, _ ≤ ∑ j : Fin n, n / 2 := sum_le_sum fun j _ => hj j
      _ = n * (n / 2) := by simp
  -- pigeonhole
  have hex : ∃ l, (C l).card ≤ n / 2 := by
    by_contra hcon
    push Not at hcon
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne (fun l _ => hcon l) (f := fun _ => n / 2)
    simp at this
    omega
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, ?_⟩
  have hsplit : (univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card + (C l).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun j : Fin n => FarApart G d (x j) (y (pair l j)))
    simpa [C, hnot] using this
  have : (n : ℝ) ≤ 2 * ((univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card : ℝ) := by
    have h2 : n ≤ 2 * (univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card := by omega
    exact_mod_cast h2
  linarith


end Averaging

section CircuitCode
variable {κ G : Type} [Fintype κ] [Fintype G] [DecidableEq κ] [DecidableEq G] {n : ℕ}

/-- The one-bit network code of a circuit whose `Fin n`-inputs are the sources, whose other
inputs are constants `c`, and whose gates `tg j` evaluate to the source bits: every arc carries
the value of its tail. -/
noncomputable def circuitCode (C : Circuit (Fin n ⊕ κ) G) (c : κ → Bool) (tg : Fin n → G)
    (hcorrect : ∀ (A : Fin n → Bool) (j : Fin n),
      C.val (Sum.elim A c) (Sum.inr (tg j)) = A j) :
    BitCode C.graph (fun j : Fin n => (Sum.inl (Sum.inl j) : (Fin n ⊕ κ) ⊕ G))
      (fun j => Sum.inr (tg j)) where
  arc u v := ∃ g, v = Sum.inr g ∧ u ∈ C.pred g
  arc_adj u v := by
    rintro ⟨g, rfl, hu⟩
    rw [Circuit.adj_iff]
    refine ⟨?_, Or.inl ⟨g, rfl, hu⟩⟩
    rintro rfl
    have := C.nrank_lt hu
    simp at this
  rank := C.nrank
  arc_rank u v := by
    rintro ⟨g, rfl, hu⟩
    simpa using C.nrank_lt hu
  f u _ inm b := match u with
    | Sum.inl (Sum.inl _) => b
    | Sum.inl (Sum.inr k) => c k
    | Sum.inr g => C.fn g ((C.pred g).map inm)
  f_local u v inm inm' b := by
    rintro _ h
    cases u with
    | inl p => cases p <;> rfl
    | inr g =>
      show C.fn g _ = C.fn g _
      congr 1
      exact List.map_congr_left fun w hw => h w ⟨g, rfl, hw⟩
  msg A u _ := C.val (Sum.elim A c) u
  msg_spec A u v := by
    rintro _
    cases u with
    | inl p =>
      rcases p with j | k
      · have := srcBit_eq (fun j : Fin n => (Sum.inl (Sum.inl j) : (Fin n ⊕ κ) ⊕ G))
          (by intro a b h; simpa using h) A j
        show C.val _ (Sum.inl (Sum.inl j)) = _
        simp only [Circuit.val_inl, this]
        simp
      · simp
    | inr g =>
      show C.val _ (Sum.inr g) = C.fn g _
      rw [C.val_inr]
      congr 1
      refine List.map_congr_left fun w hw => ?_
      exact (if_pos (⟨g, rfl, hw⟩ : ∃ g', (Sum.inr g : (Fin n ⊕ κ) ⊕ G) = Sum.inr g' ∧ w ∈ C.pred g')).symm
  dec j inm := C.fn (tg j) ((C.pred (tg j)).map inm)
  dec_local j inm inm' h := by
    show C.fn _ _ = C.fn _ _
    congr 1
    exact List.map_congr_left fun w hw => h w ⟨tg j, rfl, hw⟩
  dec_correct A j := by
    rw [← hcorrect A j, C.val_inr]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    exact if_pos (⟨tg j, rfl, hw⟩ : ∃ g', (Sum.inr (tg j) : (Fin n ⊕ κ) ⊕ G) = Sum.inr g' ∧
      w ∈ C.pred g')

end CircuitCode


section Network
variable {n : ℕ} {GM : Type} [Fintype GM] [DecidableEq GM]

lemma logb_four (x : ℝ) : Real.logb 4 x = Real.logb 2 x / 2 := by
  unfold Real.logb
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]; ring

/-- The network of a shift circuit built from a multiplier with fan-in and fan-out at most two:
the wire graph has maximum degree at most four, the `2n` terminals are distinct, there is a
one-bit code of rate one, and every flow of rate `r` satisfies `r ≤ 16 s / (n log_2 n)`, where
`s ≤ (size of the multiplier) + 8 n` is the number of gates. -/
theorem network_of_multiplier (hn : 2 ≤ n) (M : Circuit (Fin n ⊕ Fin n) GM)
    (z : Fin (2 * n) → (Fin n ⊕ Fin n) ⊕ GM) (hM : ComputesMul M z) (hfan : M.FanLE 2 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (s t : Fin n → V) (size : ℕ),
      size ≤ M.size + 8 * n ∧ G.maxDegree ≤ 4 ∧ Function.Injective (Sum.elim s t) ∧
      G.edgeFinset.card ≤ 2 * size ∧ (∃ c : BitCode G s t, c.Rate1) ∧
      ∀ r, Flow.Feasible G s t r → r ≤ 16 * (size : ℝ) / (n * Real.logb 2 n) := by
  set m := Nat.clog 2 n with hm_def
  have hm : 1 ≤ m := Nat.clog_pos (by norm_num) (by omega)
  have hnm : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
  have hlt : 2 ^ (m - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  set C := Shift.shiftCirc hm hnm M with hC_def
  have hC : C.FanLE 2 2 := Shift.shiftCirc_fanLE hm hnm M hfan
  have hsize : C.size ≤ M.size + 8 * n := by
    have h1 : C.size ≤ 4 * 2 ^ m + M.size := Shift.shiftCirc_size hm hnm M
    omega
  have hdeg : C.graph.maxDegree ≤ 2 * 2 := Circuit.degree_le C 2 2 hC
  set out := Shift.outN hm hnm with hout
  let x : Fin n → (Fin n ⊕ Fin m) ⊕ (Decoder.Gate m ⊕ GM) := fun j => Sum.inl (Sum.inl j)
  let y : Fin (2 * n) → (Fin n ⊕ Fin m) ⊕ (Decoder.Gate m ⊕ GM) := fun k => Circuit.phi out (z k)
  have hy : Function.Injective y :=
    (Circuit.phi_injective out (Shift.outN_injective hm hnm)).comp (outputs_injective hM)
  let pair : Fin n → Fin n → Fin (2 * n) := fun l j => ⟨l.1 + j.1, by have := l.2; have := j.2; omega⟩
  have hp : ∀ j, Function.Injective fun l => pair l j := by
    intro j a b h
    simp only [pair, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  obtain ⟨l, hl⟩ := exists_far_shift' C.graph n (by omega) x y hy pair hp
    ((1 / 2) * Real.logb (2 * ((2 : ℕ) : ℝ)) n)
    (fun v => ball_half C.graph 2 (by norm_num) n (by omega) hdeg v)
  -- the chosen shift as digits
  set e : Fin m → Bool := fun k => l.1.testBit k with he
  have hofBits : Nat.ofBits e = l.1 := by
    rw [he, Nat.ofBits_testBit, Nat.mod_eq_of_lt (lt_of_lt_of_le l.2 hnm)]
  have hzg : ∀ k, ∃ g, z k = Sum.inr g := fun k => outputs_gate hM k
  choose zg hzg using hzg
  let tg : Fin n → Decoder.Gate m ⊕ GM := fun j => Sum.inr (zg (pair l j))
  have hty : ∀ j, (Sum.inr (tg j) : (Fin n ⊕ Fin m) ⊕ (Decoder.Gate m ⊕ GM)) = y (pair l j) := by
    intro j
    simp only [y, tg, hzg, Circuit.phi]
  have hcorrect : ∀ (A : Fin n → Bool) (j : Fin n),
      C.val (Sum.elim A e) (Sum.inr (tg j)) = A j := by
    intro A j
    rw [hty]
    exact Shift.shift_val hm hnm hM A e (by rw [hofBits]; exact l.2) j (pair l j) (by
      simp [pair, hofBits, add_comm])
  refine ⟨_, inferInstance, inferInstance, C.graph, inferInstance, x, fun j => Sum.inr (tg j),
    C.size, hsize, ?_, ?_, ?_, ⟨circuitCode C e tg hcorrect, (circuitCode C e tg hcorrect).rate1⟩, ?_⟩
  · simpa using hdeg
  · -- the terminals are distinct
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · simp only [Sum.elim_inl, x, Sum.inl.injEq] at hab
      exact congrArg Sum.inl hab
    · simp [x] at hab
    · simp [x] at hab
    · simp only [Sum.elim_inr] at hab
      have h1 : zg (pair l a) = zg (pair l b) := by simpa [tg] using hab
      have h2 : z (pair l a) = z (pair l b) := by rw [hzg, hzg, h1]
      have h3 := outputs_injective hM h2
      simp only [pair, Fin.mk.injEq] at h3
      exact congrArg Sum.inr (Fin.ext (by omega))
  · exact Circuit.edges_le C 2 hC.1
  · intro r hr
    obtain ⟨hr0, f, hf⟩ := hr
    have hd0 : (0 : ℝ) ≤ (1 / 2) * Real.logb (2 * ((2 : ℕ) : ℝ)) n := by
      have : 0 ≤ Real.logb (2 * ((2 : ℕ) : ℝ)) n :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
      exact mul_nonneg (by norm_num) this
    have hb := Flow.flow_edge_bound C.graph x (fun j => Sum.inr (tg j)) _ r hd0 hr0 f hf (by
      simpa [hty] using hl)
    have hE : (C.graph.edgeFinset.card : ℝ) ≤ 2 * C.size := by
      exact_mod_cast Circuit.edges_le C 2 hC.1
    have hL : 0 < Real.logb 2 n :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Fintype.card_fin] at hb
    have h4 : Real.logb (2 * ((2 : ℕ) : ℝ)) n = Real.logb 2 n / 2 := by
      have := logb_four (n : ℝ)
      simpa [show (2 : ℝ) * 2 = 4 by norm_num] using this
    rw [h4] at hb
    rw [le_div_iff₀ (by positivity)]
    have e : r * ((n : ℝ) * Real.logb 2 n) =
        8 * (r * ((n : ℝ) / 2) * (1 / 2 * (Real.logb 2 n / 2))) := by ring
    rw [e]
    linarith

end Network

end Net
end U10C4
