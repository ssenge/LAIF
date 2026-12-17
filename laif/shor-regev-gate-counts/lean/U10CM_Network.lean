import U10CM_Circuits
import ShorF

/-! Shift gates, unit edge capacities and fractional flow. -/

namespace U10CM
open Filter Finset ShorB ShorC ShorD ShorE
noncomputable section

/-- Two literals per address bit, with at most four gates per tree branch
for conjunctions and copies. -/
def decoder (m : ℕ) := 2 * m + ∑ i ∈ range m, 4 * 2 ^ i

lemma decoder_sum (m : ℕ) : decoder m + 4 = 2 * m + 4 * 2 ^ m := by
  induction m with
  | zero => simp [decoder]
  | succ m ih =>
    unfold decoder at *
    rw [sum_range_succ, pow_succ]
    omega

lemma decoder_le {n : ℕ} (hn : 2 ≤ n) : decoder (Nat.clog 2 n) ≤ 10 * n := by
  have hp := padded_le hn
  have hm : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have := decoder_sum (Nat.clog 2 n)
  omega

/-- The selected sink carries the source bit in the full 2n output word. -/
def Decodes (n : ℕ) : Prop :=
  ∀ (l j : Fin n) (x : ℕ), x < 2 ^ n →
    (x * 2 ^ l.val).testBit (shiftPair2 n l.val j).val = x.testBit j.val

lemma shift_decodes (n : ℕ) : Decodes n := by
  intro l j x _
  rw [shiftPair2_val n _ l.isLt, Nat.testBit_mul_two_pow]
  simp

lemma multiplier_shift {n : ℕ} {c : List Ins} (h : ComputesMul n c)
    (l j : Fin n) (x : ℕ) (hx : x < 2 ^ n) :
    (runC c (bits n x ++ bits n (2 ^ l.val))).take (2 * n) =
      bits (2 * n) (x * 2 ^ l.val) ∧
    (x * 2 ^ l.val).testBit (shiftPair2 n l.val j).val = x.testBit j.val :=
  ⟨h _ _ hx ((pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).2 l.isLt),
    shift_decodes n l j x hx⟩

def shiftSize (M : Cost) (n : ℕ) := max (M n) 0 + (decoder (Nat.clog 2 n) : ℝ)

/-- Network counters. The flow counter is the upper budget from charging
four edges per gate at distance log base 8 of n divided by two. -/
def network (M : Cost) : NetFamily where
  maxDeg := fun _ => 4
  codingRate := fun n => open Classical in if Decodes n then 1 else 0
  size := shiftSize M
  flowRate := fun n => 4 * (4 : ℝ) * shiftSize M n / (n * Real.logb (2 * (4 : ℝ)) n)

lemma shift_size_bound {M : Cost} (h : Thm1Cost (1 / 2) M) : SizeBound (shiftSize M) := by
  intro ε he
  have hd : 0 < ε / 2 := by linarith
  obtain ⟨K, N, hk, hK⟩ := Bnd.exists_nonneg h (ε / 2) hd
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_log,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop N, eventually_log_rpow_ge (K + 10) _ hd]
    with n hn hl hN hc
  have hm := hK n hN
  rw [Real.rpow_one] at hm
  have hl0 : 0 < Real.log n := by linarith
  have hm' : max (M n) 0 ≤ K * n * Real.log n ^ (1 / 2 + ε / 2) :=
    max_le hm (by positivity)
  have hd' : (decoder (Nat.clog 2 n) : ℝ) ≤ 10 * n := by exact_mod_cast decoder_le hn
  have hp : 1 ≤ Real.log n ^ (1 / 2 + ε / 2) := Real.one_le_rpow hl (by linarith)
  unfold shiftSize
  calc
    _ ≤ (K + 10) * (n * Real.log n ^ (1 / 2 + ε / 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ Real.log n ^ (ε / 2) * (n * Real.log n ^ (1 / 2 + ε / 2)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [show (1 / 2 + ε : ℝ) = ε / 2 + (1 / 2 + ε / 2) by ring,
        Real.rpow_add hl0 (ε / 2)]
      ring

section Graph
variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
lemma far_outputs (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → V) (y : Fin (2 * n) → V) (hy : Function.Injective y)
    (hd : G.maxDegree ≤ 4) :
    ∃ l : Fin n, (n : ℝ) / 2 ≤
      ((univ.filter fun j : Fin n => FarApart G (CircuitFamily.dist 4 n)
        (x j) (y (shiftPair2 n l.val j))).card : ℝ) := by
  let d := CircuitFamily.dist 4 n
  let close := fun l j : Fin n => y (shiftPair2 n l.val j) ∈ ballR G (x j) d
  let count := fun l : Fin n => (univ.filter fun j => close l j).card
  have hb : ∀ j : Fin n, (univ.filter fun l => close l j).card ≤ n / 2 := by
    intro j
    have hinj : Function.Injective fun l : Fin n => y (shiftPair2 n l.val j) :=
      hy.comp (shiftPair2_injective_shift n j)
    have hcard : (univ.filter fun l => close l j).card ≤ (ballR G (x j) d).card :=
      card_le_card_of_injOn (fun l => y (shiftPair2 n l.val j))
        (fun _ hl => (mem_filter.mp hl).2) hinj.injOn
    have hball : 2 * (ballR G (x j) d).card ≤ n :=
      ball_half G 4 (by decide) n hn (by omega) _
    omega
  have hsum : ∑ l, count l ≤ ∑ _j : Fin n, n / 2 := by
    calc
      _ = ∑ j : Fin n, (univ.filter fun l => close l j).card := by
        simp only [count, card_filter]
        exact sum_comm
      _ ≤ _ := sum_le_sum fun j _ => hb j
  have hsome : ∃ l, count l ≤ n / 2 := by
    by_contra! h
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    exact (not_lt_of_ge hsum) (sum_lt_sum_of_nonempty hne (fun l _ => h l))
  obtain ⟨l, hl⟩ := hsome
  refine ⟨l, ?_⟩
  let far := fun j : Fin n => FarApart G d (x j) (y (shiftPair2 n l.val j))
  have he : ∀ j, ¬ far j ↔ close l j := by
    intro j
    simp only [far, close, FarApart, not_forall, not_le, ballR, mem_filter, mem_univ, true_and]
  have hs : (univ.filter far).card + count l = n := by
    simpa [he, count] using card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) far
  have h2 : (n : ℝ) ≤ 2 * ((univ.filter far).card : ℝ) :=
    by exact_mod_cast (show n ≤ 2 * (univ.filter far).card by omega)
  change (n : ℝ) / 2 ≤ ((univ.filter far).card : ℝ)
  linarith

/-- The budget bounds every feasible unit capacity flow on the undirected wiring. -/
lemma flow_budget {n : ℕ} (hn : 2 ≤ n) (M : Cost) (C : Circuit 2 V)
    (x : Fin n → V) (y : Fin (2 * n) → V) (hy : Function.Injective y)
    (hsize : (C.size : ℝ) ≤ shiftSize M n) :
    C.graph.maxDegree ≤ (network M).maxDeg n ∧
    ∃ l : Fin n, ∀ r : ℝ, IsFlowOfRate C.graph x (fun j => y (shiftPair2 n l.val j)) r →
      r ≤ (network M).flowRate n := by
  classical
  have hd : C.graph.maxDegree ≤ 4 := undirected_degree_le C
  obtain ⟨l, hl⟩ := far_outputs C.graph hn x y hy hd
  refine ⟨hd, l, fun r hr => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < Real.logb (2 * (4 : ℝ)) n := Real.logb_pos (by norm_num) (by linarith)
  have hd' : 0 ≤ CircuitFamily.dist 4 n := by
    unfold CircuitFamily.dist
    push_cast
    positivity
  have hf := flow_edge_bound C.graph x (fun j => y (shiftPair2 n l.val j))
    (CircuitFamily.dist 4 n) r hd' hr (by rw [Fintype.card_fin]; exact hl)
  have he : (C.graph.edgeFinset.card : ℝ) ≤ 2 * (C.size : ℝ) :=
    by exact_mod_cast circuit_edges_le C
  have hcap : (C.graph.edgeFinset.card : ℝ) ≤ 4 * shiftSize M n :=
    he.trans (mul_le_mul (by norm_num) hsize (Nat.cast_nonneg _) (by norm_num))
  rw [Fintype.card_fin] at hf
  unfold CircuitFamily.dist at hf
  push_cast at hf
  change r ≤ 4 * (4 : ℝ) * shiftSize M n / (n * Real.logb (2 * (4 : ℝ)) n)
  rw [le_div_iff₀ (mul_pos (by linarith) hb)]
  calc
    _ = 4 * (r * ((n : ℝ) / 2) * (1 / 2 * Real.logb (2 * (4 : ℝ)) n)) := by ring
    _ ≤ 4 * (4 * shiftSize M n) := mul_le_mul_of_nonneg_left (hf.trans hcap) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end Graph

/-- Corollary 4. The achieved bit rate and the fractional routing upper bound
for the shift family with n unit demands. -/
theorem corollary4 {M : Cost} (h : Thm1Cost (1 / 2) M) :
    (∀ n : ℕ, 2 ≤ n → (network M).maxDeg n ≤ 4 ∧ (network M).codingRate n = 1) ∧
    FlowGapBound (network M).flowRate ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 0 < (network M).flowRate n →
      Real.log n ^ (1 / 2 - ε) ≤ (network M).codingRate n / (network M).flowRate n) := by
  apply cor4_network_gap 4 (by decide) (network M) (shift_size_bound h)
  intro n _
  exact ⟨le_rfl, by simp [network, shift_decodes], by norm_num [network]⟩

/-- The least multiplier realizes the shift budget. For every ε the same
threshold works for every unit capacity flow on every such wiring. -/
theorem network_from_machine {T : Templates}
    (hp : ∀ j : ℕ, 1 ≤ j → P_j product T j)
    (hs : ∀ j : ℕ, 1 ≤ j → PhaseSimulation T j) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧
      shiftSize ShorG.Msize n = (sizeC c : ℝ) + decoder (Nat.clog 2 n) ∧
      (∀ (l j : Fin n) (x : ℕ), x < 2 ^ n →
        (runC c (bits n x ++ bits n (2 ^ l.val))).take (2 * n) =
          bits (2 * n) (x * 2 ^ l.val) ∧
        (x * 2 ^ l.val).testBit (shiftPair2 n l.val j).val = x.testBit j.val) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Circuit 2 V)
        (x : Fin n → V) (y : Fin (2 * n) → V), Function.Injective y →
        (C.size : ℝ) ≤ shiftSize ShorG.Msize n →
        C.graph.maxDegree ≤ 4 ∧ ∃ l : Fin n, ∀ r : ℝ,
          IsFlowOfRate C.graph x (fun j => y (shiftPair2 n l.val j)) r →
          r ≤ Real.log n ^ (-1 / 2 + ε) := by
  obtain ⟨⟨_, _, hc⟩, hM⟩ := multiplication hp hs
  filter_upwards [hc, (corollary4 hM).2.1 ε he, eventually_ge_atTop (2 : ℕ)]
    with n hn hf hn2
  obtain ⟨a, hv, hm, _⟩ := hn
  have hne : (ShorG.sizes n).Nonempty := ⟨_, a, hv, hm, rfl⟩
  obtain ⟨c, hv', hm', hsize⟩ := Nat.sInf_mem hne
  change sizeC c = ShorG.msize n at hsize
  refine ⟨c, hv', hm', ?_, multiplier_shift hm', ?_⟩
  · simp [shiftSize, ShorG.Msize, hsize]
  · intro V _ _ C x y hy hC
    obtain ⟨hd, l, hl⟩ := flow_budget hn2 ShorG.Msize C x y hy hC
    exact ⟨hd, l, fun r hr => (hl r hr).trans hf⟩

end
end U10CM
