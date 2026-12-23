import VaryingLatencyNot.Model

/-!
# Input off: spreading the spikes

If every neuron outside `F` has only light edges from `F` and a small load, then there are latencies for which no neuron
outside `F` ever fires.
-/

noncomputable section

namespace VaryingLatencyNot

open Finset Classical

variable {V : Type*} [Fintype V]

/-- `v` is strong if its self-loop alone keeps it firing. -/
def Strong (w : V → V → ℝ) (b : V → ℝ) (v : V) : Prop := b v ≤ w v v

/-- The load of `u` from the excitatory neurons of `F`: a strong neuron counts `L` times. -/
def load (w : V → V → ℝ) (b : V → ℝ) (L : ℕ) (F : Finset V) (u : V) : ℝ :=
  ∑ v, if v ∈ F ∧ Exc w v then w v u * (if Strong w b v then (L : ℝ) else 1) else 0

/-- Items lighter than `β` with total weight below `h β / 2` fit into `h` bins of capacity less than `β`. -/
theorem pack {ι : Type*} (a : ι → ℝ) {β : ℝ} (hβ : 0 < β) {h : ℕ} (h0 : 0 < h) (A : Finset ι)
    (ha : ∀ i ∈ A, 0 ≤ a i ∧ a i < β) (hA : 2 * ∑ i ∈ A, a i < h * β) :
    ∃ ρ : ι → Fin h, ∀ r, ∑ i ∈ A with ρ i = r, a i < β := by
  revert ha hA
  refine Finset.induction_on_min_value a A ?_ ?_
  · intro _ _
    exact ⟨fun _ => ⟨0, h0⟩, fun r => by simpa using hβ⟩
  · intro i s hi hmin ih ha hA
    rw [sum_insert hi] at hA
    have hai := ha i (mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j ∧ a j < β := fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨ρ, hρ⟩ := ih has (by linarith)
    have hex : ∃ r, a i + ∑ j ∈ s with ρ j = r, a j < β := by
      by_contra hne
      push_neg at hne
      have hbin : ∀ r, β / 2 ≤ ∑ j ∈ s with ρ j = r, a j := by
        intro r
        by_cases hbig : β / 2 ≤ a i
        · have hpos : 0 < ∑ j ∈ s with ρ j = r, a j := by linarith [hne r]
          obtain ⟨j, hj⟩ : (s.filter (fun j => ρ j = r)).Nonempty := by
            by_contra he
            rw [not_nonempty_iff_eq_empty] at he
            rw [he, sum_empty] at hpos
            exact lt_irrefl _ hpos
          have h1 : a j ≤ ∑ j ∈ s with ρ j = r, a j :=
            single_le_sum (f := a) (fun k hk => (has k (mem_filter.1 hk).1).1) hj
          linarith [hmin j (mem_filter.1 hj).1]
        · linarith [hne r]
      have htot : ∑ r : Fin h, ∑ j ∈ s with ρ j = r, a j = ∑ j ∈ s, a j :=
        sum_fiberwise s ρ a
      have h2 : ∑ _r : Fin h, β / 2 ≤ ∑ r : Fin h, ∑ j ∈ s with ρ j = r, a j := sum_le_sum fun r _ => hbin r
      rw [htot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith [hai.1]
    obtain ⟨r₀, hr₀⟩ := hex
    refine ⟨Function.update ρ i r₀, fun r => ?_⟩
    have hsame : ∑ j ∈ s with Function.update ρ i r₀ j = r, a j = ∑ j ∈ s with ρ j = r, a j := by
      refine sum_congr (filter_congr fun j hj => ?_) fun _ _ => rfl
      rw [Function.update_of_ne (fun h : j = i => hi (by rw [← h]; exact hj))]
    rw [filter_insert]
    split_ifs with hr
    · rw [Function.update_self] at hr
      rw [sum_insert (fun h => hi (mem_filter.1 h).1), hsame, ← hr]
      exact hr₀
    · rw [hsame]; exact hρ r

theorem add_sub_mod {L : ℕ} (hL : 0 < L) (s : ℕ) : (s + (L - s % L)) % L = 0 := by
  have h1 := Nat.div_add_mod s L
  have h2 := Nat.mod_lt s hL
  have : s + (L - s % L) = L * (s / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.mul_mod_right]

variable {w : V → V → ℝ} {b : V → ℝ} {S : Finset V} {x : V}

theorem silent_outside {L : ℕ} (hL : 2 ≤ L) (hw : Signed w) {F : Finset V} (hS : ∀ v ∈ S, v ≠ x → v ∈ F)
    (hb : ∀ u, u ∉ F → u ≠ x → 0 < b u)
    (hlight : ∀ u, u ∉ F → u ≠ x → ∀ v ∈ F, Exc w v → w v u < b u)
    (hload : ∀ u, u ∉ F → u ≠ x → load w b L F u < (L - 1) * b u / 4) (hx : x ∉ F) :
    ∃ l : V → V → ℕ → ℕ, (∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) ∧
      ∀ τ u, u ∉ F → u ≠ x → ¬ Fires w b S x (fun _ => False) l τ u := by
  obtain ⟨h, hh1, hh2, hh3⟩ : ∃ h, 0 < h ∧ 2 * h ≤ L ∧ L ≤ 2 * h + 1 := ⟨L / 2, by omega, by omega, by omega⟩
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hhr : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hh3
  -- bins for the weak neurons
  have hbins : ∀ u, ∃ ρ : V → ℕ, (∀ v, 1 ≤ ρ v ∧ ρ v ≤ h) ∧ (u ∉ F → u ≠ x → ∀ r,
      ∑ v, (if (v ∈ F ∧ Exc w v ∧ ¬ Strong w b v) ∧ ρ v = r then w v u else 0) < b u) := by
    intro u
    by_cases hu : u ∉ F ∧ u ≠ x
    · obtain ⟨huF, hux⟩ := hu
      have hbu := hb u huF hux
      have hsum : ∑ v ∈ univ.filter (fun v => v ∈ F ∧ Exc w v ∧ ¬ Strong w b v), w v u ≤ load w b L F u := by
        rw [sum_filter, load]
        refine sum_le_sum fun v _ => ?_
        by_cases h1 : v ∈ F ∧ Exc w v
        · have h0 := h1.2 u
          by_cases h2 : Strong w b v
          · rw [if_neg (fun h => h.2.2 h2), if_pos h1, if_pos h2]; positivity
          · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_neg h2, mul_one]
        · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1]
      obtain ⟨ρ, hρ⟩ := pack (fun v => w v u) hbu hh1
        (univ.filter (fun v => v ∈ F ∧ Exc w v ∧ ¬ Strong w b v))
        (fun v hv => ⟨(mem_filter.1 hv).2.2.1 u, hlight u huF hux v (mem_filter.1 hv).2.1 (mem_filter.1 hv).2.2.1⟩)
        (by nlinarith [hload u huF hux])
      refine ⟨fun v => (ρ v).1 + 1, fun v => ⟨Nat.le_add_left _ _, (ρ v).2⟩, fun _ _ r => ?_⟩
      by_cases hr : 1 ≤ r ∧ r ≤ h
      · have := hρ ⟨r - 1, by omega⟩
        rw [filter_filter, sum_filter] at this
        refine lt_of_le_of_lt (le_of_eq (sum_congr rfl fun v _ => ?_)) this
        refine if_congr (and_congr_right fun _ => ?_) rfl rfl
        rw [Fin.ext_iff]; simp only; omega
      · rw [sum_eq_zero]
        · exact hbu
        · intro v _
          refine if_neg fun h' => hr ?_
          have := (ρ v).2
          have h2 : (ρ v).1 + 1 = r := h'.2
          omega
    · exact ⟨fun _ => 1, fun _ => ⟨le_refl _, hh1⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hu⟩
  choose ρ hρ1 hρ2 using hbins
  let l : V → V → ℕ → ℕ := fun u v s =>
    if v ∈ F then L - s % L else if Strong w b u then (if s % L < h then h + 1 else 1)
    else (if s % L = 0 then ρ v u else 1)
  have hl : ∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L := by
    intro u v s
    have h1 := Nat.mod_lt s (show 0 < L by omega)
    have h2 := hρ1 v u
    simp only [l]
    split_ifs <;> omega
  refine ⟨l, hl, ?_⟩
  set Fi := Fires w b S x (fun _ => False) l with hFi
  have hxn : ∀ τ, ¬ Fi τ x := fun τ h => (fires_input (w := w) (b := b) (S := S) (l := l) τ).1 h
  -- weak neurons of `F` fire only at the start of a block
  have hweak : ∀ τ, ∀ v ∈ F, Exc w v → ¬ Strong w b v → Fi τ v → τ % L = 0 := by
    intro τ v hv hev hsv hf
    cases τ with
    | zero => simp
    | succ τ =>
      by_contra hne
      have hvx : v ≠ x := fun h => hx (h ▸ hv)
      rw [hFi, fires_succ hvx, ← hFi] at hf
      apply hsv
      refine hf.trans ?_
      have : ∀ u, arr w l Fi τ u v ≤ if u = v then w v v else 0 := by
        intro u
        by_cases huv : u = v
        · subst huv
          rw [if_pos rfl]
          have := arr_le (l := l) (F := Fi) (τ := τ) (hev u) {τ} (fun s _ hs2 _ => by
            rw [lat, if_pos rfl] at hs2; simp; omega)
          simpa using this
        · rw [if_neg huv]
          refine le_of_eq (arr_eq_zero fun s _ hs2 _ => hne ?_)
          rw [lat, if_neg huv] at hs2
          simp only [l, if_pos hv] at hs2
          rw [← hs2]; exact add_sub_mod (by omega) s
      refine (sum_le_sum fun u _ => this u).trans ?_
      simp
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
  intro u hu hux hf
  cases τ with
  | zero =>
    rw [hFi, fires_zero hux] at hf
    exact hu (hS u hf hux)
  | succ τ =>
    rw [hFi, fires_succ hux, ← hFi] at hf
    have hbu := hb u hu hux
    have hmod := Nat.mod_lt τ (show 0 < L by omega)
    -- bound for each source
    have key : ∀ v, arr w l Fi τ v u ≤ if v ∈ F ∧ Exc w v then
        (if Strong w b v then (if h < τ % L + 1 then 2 * w v u else 0)
          else (if ρ u v = τ % L + 1 then w v u else 0)) else 0 := by
      intro v
      by_cases hvF : v ∈ F
      swap
      · rw [if_neg (fun h => hvF h.1)]
        refine le_of_eq (arr_eq_zero fun s hs _ hfs => ?_)
        by_cases hvx : v = x
        · exact hxn s (hvx ▸ hfs)
        · exact ih s (by omega) v hvF hvx hfs
      by_cases hev : Exc w v
      swap
      · rw [if_neg (fun h => hev h.2)]
        exact arr_nonpos ((hw v).resolve_left hev u)
      rw [if_pos ⟨hvF, hev⟩]
      have hvu : v ≠ u := fun h => hu (h ▸ hvF)
      by_cases hsv : Strong w b v
      · rw [if_pos hsv]
        have hA : ∀ s, s ≤ τ → s + lat l v u s = τ + 1 → Fi s v → (h < τ % L + 1 ∧ s ∈ ({τ, τ - h} : Finset ℕ)) := by
          intro s hs hs2 _
          rw [lat, if_neg hvu] at hs2
          simp only [l, if_neg hu, if_pos hsv] at hs2
          split_ifs at hs2 with hsh
          · have h1 : τ = s + h := by omega
            have h2 : τ % L = s % L + h := by
              rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show h < L by omega), Nat.mod_eq_of_lt (by omega)]
            refine ⟨by omega, ?_⟩
            simp; right; omega
          · have h1 : s = τ := by omega
            subst h1
            exact ⟨by omega, by simp⟩
        split_ifs with hr
        · refine (arr_le (hev u) {τ, τ - h} fun s h1 h2 h3 => (hA s h1 h2 h3).2).trans ?_
          have : ((({τ, τ - h} : Finset ℕ).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
          nlinarith [hev u]
        · exact le_of_eq (arr_eq_zero fun s h1 h2 h3 => hr (hA s h1 h2 h3).1)
      · rw [if_neg hsv]
        have hA : ∀ s, s ≤ τ → s + lat l v u s = τ + 1 → Fi s v → (ρ u v = τ % L + 1 ∧ s = τ + 1 - ρ u v) := by
          intro s hs hs2 hfs
          have h0 := hweak s v hvF hev hsv hfs
          rw [lat, if_neg hvu] at hs2
          simp only [l, if_neg hu, if_neg hsv, if_pos h0] at hs2
          have h3 := hρ1 u v
          have h1 : τ = s + (ρ u v - 1) := by omega
          have h2 : τ % L = ρ u v - 1 := by
            rw [h1, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        split_ifs with hr
        · refine (arr_le (hev u) {τ + 1 - ρ u v} fun s h1 h2 h3 => ?_).trans (by simp)
          rw [mem_singleton]; exact (hA s h1 h2 h3).2
        · exact le_of_eq (arr_eq_zero fun s h1 h2 h3 => hr (hA s h1 h2 h3).1)
    have hpot := hf.trans (sum_le_sum fun v _ => key v)
    by_cases hr : h < τ % L + 1
    · have hle : ∑ v, (if v ∈ F ∧ Exc w v then
          (if Strong w b v then (if h < τ % L + 1 then 2 * w v u else 0)
            else (if ρ u v = τ % L + 1 then w v u else 0)) else 0) ≤ 2 / L * load w b L F u := by
        rw [load, mul_sum]
        refine sum_le_sum fun v _ => ?_
        by_cases h1 : v ∈ F ∧ Exc w v
        · have h0 := h1.2 u
          rw [if_pos h1, if_pos h1]
          by_cases h2 : Strong w b v
          · rw [if_pos h2, if_pos h2, if_pos hr]
            refine le_of_eq ?_
            field_simp
          · rw [if_neg h2, if_neg h2, if_neg (by have := hρ1 u v; omega)]
            positivity
        · rw [if_neg h1, if_neg h1, mul_zero]
      have h3 := hpot.trans hle
      have h4 : 2 / (L : ℝ) * load w b L F u < 2 / L * ((L - 1) * b u / 4) :=
        mul_lt_mul_of_pos_left (hload u hu hux) (by positivity)
      have h5 : 2 / (L : ℝ) * ((L - 1) * b u / 4) ≤ b u := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have hle : ∑ v, (if v ∈ F ∧ Exc w v then
          (if Strong w b v then (if h < τ % L + 1 then 2 * w v u else 0)
            else (if ρ u v = τ % L + 1 then w v u else 0)) else 0) ≤
          ∑ v, (if (v ∈ F ∧ Exc w v ∧ ¬ Strong w b v) ∧ ρ u v = τ % L + 1 then w v u else 0) := by
        refine sum_le_sum fun v _ => ?_
        by_cases h1 : v ∈ F ∧ Exc w v
        · rw [if_pos h1]
          by_cases h2 : Strong w b v
          · rw [if_pos h2, if_neg hr, if_neg (fun h => h.1.2.2 h2)]
          · rw [if_neg h2]
            refine le_of_eq (if_congr ⟨fun h => ⟨⟨h1.1, h1.2, h2⟩, h⟩, fun h => h.2⟩ rfl rfl)
        · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1.1, h.1.2.1⟩)]
      exact lt_irrefl _ (hpot.trans_lt (hle.trans_lt (hρ2 u hu hux _)))

end VaryingLatencyNot
