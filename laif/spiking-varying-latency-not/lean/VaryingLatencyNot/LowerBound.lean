import VaryingLatencyNot.Fast

/-!
# NOT needs more than `L (L - 18) / 256` neurons if latencies change in every round
-/

noncomputable section

namespace VaryingLatencyNot

open Finset Classical

variable {V : Type*} [Fintype V] {w : V → V → ℝ} {b : V → ℝ} {S : Finset V} {x : V} {L : ℕ}

theorem burst_congr {F G : Finset V} {t t' : V → ℕ} (hFG : F = G) (ht : ∀ v ∈ F, t v = t' v) (p : ℕ) (u : V) :
    burst w b L F t p u = burst w b L G t' p u := by
  subst hFG
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ F ∧ Exc w v
  · rw [if_pos h, if_pos h, ht v h.1]
  · rw [if_neg h, if_neg h]

theorem term_le_burst {F : Finset V} {t : V → ℕ} {p : ℕ} {u v : V} (hv : v ∈ F) (hev : Exc w v) :
    w v u * ((spk L (t v) (Strong w b v) p).card : ℝ) ≤ burst w b L F t p u := by
  have h := single_le_sum (s := univ) (f := fun v => if v ∈ F ∧ Exc w v then
    w v u * ((spk L (t v) (Strong w b v) p).card : ℝ) else 0) (fun v _ => by
      by_cases h : v ∈ F ∧ Exc w v
      · simp only [if_pos h]; exact mul_nonneg (h.2 u) (Nat.cast_nonneg _)
      · simp only [if_neg h]; exact le_refl _) (mem_univ v)
  simpa only [if_pos (And.intro hv hev), burst] using h

theorem burst_nonneg {F : Finset V} {t : V → ℕ} {p : ℕ} {u : V} : 0 ≤ burst w b L F t p u :=
  sum_nonneg fun v _ => by
    by_cases h : v ∈ F ∧ Exc w v
    · rw [if_pos h]; exact mul_nonneg (h.2 u) (Nat.cast_nonneg _)
    · rw [if_neg h]

theorem one_le_spk {L t p : ℕ} {q : Prop} (h1 : t < p) (h2 : p ≤ t + L) : 1 ≤ (spk L t q p).card :=
  card_pos.2 ⟨t, by rw [spk, mem_filter, mem_range]; exact ⟨h1, Or.inl rfl, h2⟩⟩

theorem le_spk {L t p k : ℕ} {q : Prop} (hq : q) (h1 : t + k ≤ p) (h2 : p ≤ t + L) (h3 : k + 1 ≤ L) :
    k ≤ (spk L t q p).card := by
  have : Ico t (t + k) ⊆ spk L t q p := by
    intro s hs
    rw [mem_Ico] at hs
    rw [spk, mem_filter, mem_range]
    exact ⟨by omega, Or.inr ⟨hq, by omega, by omega⟩, by omega⟩
  simpa using card_le_card this

/-- If no burst up to round `T + 8` reaches the threshold of `u`, then its edges are light and its load is small. -/
theorem light_of_no_burst {T : ℕ} (hL : 19 ≤ L) (hT : 32 * T ≤ L * (L - 18)) {F : Finset V} {t : V → ℕ}
    (ht : ∀ v ∈ F, t v ≤ T) {u : V} (hbu : 0 < b u)
    (hno : ∀ p, 1 ≤ p → p ≤ T + 8 → burst w b L F t p u < b u) :
    (∀ v ∈ F, Exc w v → w v u < b u) ∧ load w b L F u < (L - 1) * b u / 4 := by
  constructor
  · intro v hv hev
    refine lt_of_le_of_lt ?_ (hno (t v + 1) (by omega) (by have := ht v hv; omega))
    refine le_trans ?_ (term_le_burst hv hev)
    have : (1 : ℝ) ≤ ((spk L (t v) (Strong w b v) (t v + 1)).card : ℝ) := by
      exact_mod_cast one_le_spk (by omega) (by omega)
    nlinarith [hev u]
  · obtain ⟨h, H, hh1, hh2, hh3⟩ : ∃ h H, h + H = L ∧ L ≤ 2 * H ∧ L ≤ 2 * (h + 1) :=
      ⟨L / 2, L - L / 2, by omega, by omega, by omega⟩
    have hH : 0 < H := by omega
    set J := (range (T / H + 1)).filter (fun j => j * H + L ≤ T + 8) with hJ
    have hLr : (19 : ℝ) ≤ L := by exact_mod_cast hL
    have hterm : ∀ v, (if v ∈ F ∧ Exc w v then w v u * (if Strong w b v then (L : ℝ) else 1) else 0) ≤
        2 * ∑ j ∈ J, (if v ∈ F ∧ Exc w v then w v u * ((spk L (t v) (Strong w b v) (j * H + L)).card : ℝ) else 0) +
        L / 8 * (if v ∈ F ∧ Exc w v then w v u * ((spk L (t v) (Strong w b v) (T + 8)).card : ℝ) else 0) := by
      intro v
      by_cases hv : v ∈ F ∧ Exc w v
      swap
      · simp [if_neg hv]
      simp only [if_pos hv]
      have hw0 := hv.2 u
      have htv := ht v hv.1
      have hdiv := Nat.div_add_mod (t v) H
      have hmod := Nat.mod_lt (t v) hH
      have hcomm : H * (t v / H) = t v / H * H := Nat.mul_comm _ _
      by_cases hj : t v / H * H + L ≤ T + 8
      · have hmem : t v / H ∈ J := by
          rw [hJ, mem_filter, mem_range]
          exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right htv), hj⟩
        have h1 := single_le_sum (s := J) (f := fun j => w v u * ((spk L (t v) (Strong w b v) (j * H + L)).card : ℝ))
          (fun j _ => mul_nonneg hw0 (Nat.cast_nonneg _)) hmem
        have h2 : (if Strong w b v then (L : ℝ) else 1) ≤
            2 * ((spk L (t v) (Strong w b v) (t v / H * H + L)).card : ℝ) := by
          split_ifs with hs
          · have := le_spk (L := L) (t := t v) (p := t v / H * H + L) (k := h + 1) hs (by omega) (by omega) (by omega)
            have h4 : L ≤ 2 * (spk L (t v) (Strong w b v) (t v / H * H + L)).card := by omega
            exact_mod_cast h4
          · have := one_le_spk (L := L) (t := t v) (p := t v / H * H + L) (q := Strong w b v) (by omega) (by omega)
            have h4 : 1 ≤ 2 * (spk L (t v) (Strong w b v) (t v / H * H + L)).card := by omega
            exact_mod_cast h4
        have h3 := mul_le_mul_of_nonneg_left h2 hw0
        have h5 : 0 ≤ (L : ℝ) / 8 * (w v u * ((spk L (t v) (Strong w b v) (T + 8)).card : ℝ)) := by positivity
        linarith
      · have h1 : 0 ≤ ∑ j ∈ J, w v u * ((spk L (t v) (Strong w b v) (j * H + L)).card : ℝ) :=
          sum_nonneg fun j _ => mul_nonneg hw0 (Nat.cast_nonneg _)
        have h2 : (if Strong w b v then (L : ℝ) else 1) ≤
            L / 8 * ((spk L (t v) (Strong w b v) (T + 8)).card : ℝ) := by
          split_ifs with hs
          · have h4 : (8 : ℝ) ≤ ((spk L (t v) (Strong w b v) (T + 8)).card : ℝ) := by
              exact_mod_cast le_spk (L := L) (t := t v) (p := T + 8) (k := 8) hs (by omega) (by omega) (by omega)
            nlinarith
          · have h4 : (1 : ℝ) ≤ ((spk L (t v) (Strong w b v) (T + 8)).card : ℝ) := by
              exact_mod_cast one_le_spk (L := L) (t := t v) (p := T + 8) (q := Strong w b v) (by omega) (by omega)
            nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 hw0
        linarith
    have hsum := sum_le_sum fun v (_ : v ∈ univ) => hterm v
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm] at hsum
    have hJb : ∑ j ∈ J, burst w b L F t (j * H + L) u ≤ (T / H + 1 : ℕ) * b u := by
      have h1 : ∑ j ∈ J, burst w b L F t (j * H + L) u ≤ ∑ _j ∈ J, b u := by
        refine sum_le_sum fun j hj => ?_
        rw [hJ, mem_filter] at hj
        exact (hno _ (by omega) hj.2).le
      rw [sum_const, nsmul_eq_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hbu.le)
      have : J.card ≤ T / H + 1 := by
        have := card_filter_le (range (T / H + 1)) (fun j => j * H + L ≤ T + 8)
        rwa [card_range] at this
      exact_mod_cast this
    have hlast := hno (T + 8) (by omega) (le_refl _)
    have hdivr : 16 * ((T / H + 1 : ℕ) : ℝ) ≤ L - 2 := by
      have h1 : T / H * H ≤ T := Nat.div_mul_le_self T H
      have h2 : 16 * (T / H) ≤ L - 18 := by
        by_contra hlt
        push_neg at hlt
        have h3 : (L - 18 + 1) * L ≤ 16 * (T / H) * (2 * H) := Nat.mul_le_mul hlt hh2
        have h4 : 16 * (T / H) * (2 * H) = 32 * (T / H * H) := by ring
        have h5 : (L - 18 + 1) * L = L * (L - 18) + L := by ring
        omega
      have h3 : 16 * (T / H + 1) + 2 ≤ L := by omega
      have h4 : (16 * ((T / H + 1 : ℕ) : ℝ) + 2 : ℝ) ≤ L := by exact_mod_cast h3
      linarith
    have hload : load w b L F u ≤ 2 * ∑ j ∈ J, burst w b L F t (j * H + L) u + L / 8 * burst w b L F t (T + 8) u := hsum
    have h6 : (L : ℝ) / 8 * burst w b L F t (T + 8) u < L / 8 * b u :=
      mul_lt_mul_of_pos_left hlast (by positivity)
    have h7 := mul_le_mul_of_nonneg_right hdivr hbu.le
    nlinarith

/-- The first plan: all neurons that fire in round `0`, and all with a threshold of at most `0`. -/
theorem plan_start : ∃ F t r, Plan w b S x L F t r := by
  refine ⟨univ.filter (fun v => v ≠ x ∧ (v ∈ S ∨ b v ≤ 0)), fun v => if v ∈ S then 0 else 1, fun _ => 0, ?_⟩
  have hc : ∀ v ∈ univ.filter (fun v => v ≠ x ∧ (v ∈ S ∨ b v ≤ 0)),
      0 < (univ.filter (fun v => v ≠ x ∧ (v ∈ S ∨ b v ≤ 0))).card := fun v hv => card_pos.2 ⟨v, hv⟩
  refine ⟨by simp, fun v hv hvx => by simp [hv, hvx], fun v hvx hv => by simp [hv, hvx], fun v hv => ?_,
    fun v hv => hc v hv, fun u hu => ?_⟩
  · have := hc v hv
    split_ifs <;> omega
  · by_cases huS : u ∈ S
    · left; exact ⟨huS, by simp [huS]⟩
    · right
      refine ⟨by simp [huS], ?_⟩
      have := (mem_filter.1 hu).2.2.resolve_left huS
      exact this.trans burst_nonneg

theorem plan_step {F : Finset V} {t r : V → ℕ} (hP : Plan w b S x L F t r) {u : V} (hu : u ∉ F) (hux : u ≠ x)
    {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 8 * F.card + 8) (hbp : b u ≤ burst w b L F t p u) :
    Plan w b S x L (insert u F) (Function.update t u p) (Function.update r u F.card) := by
  have hne : ∀ v ∈ F, v ≠ u := fun v hv h => hu (h ▸ hv)
  have hcard : (insert u F).card = F.card + 1 := card_insert_of_notMem hu
  refine ⟨?_, fun v hv hvx => mem_insert_of_mem (hP.hS v hv hvx), fun v hvx hv => mem_insert_of_mem (hP.hb v hvx hv),
    ?_, ?_, ?_⟩
  · rw [mem_insert, not_or]; exact ⟨hux.symm, hP.hx⟩
  · intro v hv
    rw [hcard]
    rcases mem_insert.1 hv with rfl | hv
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne (hne v hv)]; have := hP.ht v hv; omega
  · intro v hv
    rw [hcard]
    rcases mem_insert.1 hv with rfl | hv
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne (hne v hv)]; have := hP.hr v hv; omega
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · right
      rw [Function.update_self, Function.update_self]
      refine ⟨hp1, hbp.trans (le_of_eq (burst_congr ?_ ?_ p v))⟩
      · ext a
        rw [mem_filter, mem_insert]
        constructor
        · intro ha
          rw [Function.update_of_ne (hne a ha)]
          exact ⟨Or.inr ha, hP.hr a ha⟩
        · rintro ⟨rfl | ha, h2⟩
          · rw [Function.update_self] at h2; exact absurd h2 (lt_irrefl _)
          · exact ha
      · intro a ha; rw [Function.update_of_ne (hne a ha)]
    · have hrv := hP.hr v hv
      rw [Function.update_of_ne (hne v hv), Function.update_of_ne (hne v hv)]
      refine (hP.ok v hv).imp id fun h => ⟨h.1, h.2.trans (le_of_eq (burst_congr ?_ ?_ _ v))⟩
      · ext a
        rw [mem_filter, mem_filter, mem_insert]
        constructor
        · rintro ⟨ha, h2⟩
          rw [Function.update_of_ne (hne a ha)]
          exact ⟨Or.inr ha, h2⟩
        · rintro ⟨rfl | ha, h2⟩
          · rw [Function.update_self] at h2
            omega
          · rw [Function.update_of_ne (hne a ha)] at h2
            exact ⟨ha, h2⟩
      · intro a ha; rw [Function.update_of_ne (hne a (mem_filter.1 ha).1)]

/-- There is a plan that cannot be extended. -/
theorem plan_closed : ∃ F t r, Plan w b S x L F t r ∧
    ∀ u, u ∉ F → u ≠ x → ∀ p, 1 ≤ p → p ≤ 8 * F.card + 8 → burst w b L F t p u < b u := by
  by_contra hne
  push_neg at hne
  have grow : ∀ n : ℕ, ∃ F t r, Plan w b S x L F t r ∧ n ≤ F.card := by
    intro n
    induction n with
    | zero => obtain ⟨F, t, r, h⟩ := plan_start (w := w) (b := b) (S := S) (x := x) (L := L); exact ⟨F, t, r, h, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨F, t, r, hP, hn⟩ := ih
      obtain ⟨u, hu, hux, p, hp1, hp2, hp3⟩ := hne F t r hP
      exact ⟨_, _, _, plan_step hP hu hux hp1 hp2 hp3, by rw [card_insert_of_notMem hu]; omega⟩
  obtain ⟨F, _, _, _, h⟩ := grow (Fintype.card V + 1)
  have := card_le_univ F
  omega

/-- The bound for two runs: with the input off and the neurons of `S` firing in round `0`, `z` fires in some round, and with the input
on and the neurons of `S'` firing in round `0`, where `S ⊆ S'`, `z` never fires. -/
theorem two_runs (hw : Signed w) {z : V} (hz : z ≠ x) {X₁ : ℕ → Prop} {S' : Finset V} (hS' : S ⊆ S')
    (h : ∀ l : V → V → ℕ → ℕ, (∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) →
      (∃ τ, Fires w b S x (fun _ => False) l τ z) ∧ ∀ τ, ¬ Fires w b S' x X₁ l τ z) :
    L * (L - 18) < 256 * (Fintype.card V - 1) := by
  have hcard : 2 ≤ Fintype.card V := by
    have := card_le_univ ({z, x} : Finset V)
    rwa [card_pair hz] at this
  by_contra hcon
  push_neg at hcon
  have hL : 19 ≤ L := by
    by_contra hlt
    have : L - 18 = 0 := by omega
    rw [this, Nat.mul_zero] at hcon
    omega
  obtain ⟨F, t, r, hP, hclosed⟩ := plan_closed (w := w) (b := b) (S := S) (x := x) (L := L)
  have hF : F.card ≤ Fintype.card V - 1 := by
    have h1 : F ⊆ univ.erase x := fun v hv => mem_erase.2 ⟨fun h => hP.hx (h ▸ hv), mem_univ v⟩
    have := card_le_card h1
    rwa [card_erase_of_mem (mem_univ x), card_univ] at this
  have hzF : z ∉ F := by
    intro hzF
    obtain ⟨l, hl, hfire⟩ := plan_fires (by omega) hw hP hS' X₁
    obtain ⟨τ, hτ⟩ := hfire z hzF
    exact (h l hl).2 τ hτ
  have hbpos : ∀ u, u ∉ F → u ≠ x → 0 < b u := fun u hu hux => by
    by_contra hb
    exact hu (hP.hb u hux (not_lt.1 hb))
  have hlight := fun u (hu : u ∉ F) (hux : u ≠ x) =>
    light_of_no_burst (T := 8 * F.card) hL (by omega) hP.ht (hbpos u hu hux) (hclosed u hu hux)
  obtain ⟨l, hl, hsil⟩ := silent_outside (S := S) (by omega) hw hP.hS hbpos (fun u hu hux => (hlight u hu hux).1)
    (fun u hu hux => (hlight u hu hux).2) hP.hx
  obtain ⟨τ, hτ⟩ := (h l hl).1
  exact hsil τ z hzF hz hτ

/-- A network that computes NOT when latencies up to `L` may change in every round has more than `L (L - 18) / 256` neurons besides
the input `x`. The firing rounds `X₁` of the input when it is on are arbitrary. -/
theorem not_needs_quadratic (hw : Signed w) {z : V} (hz : z ≠ x) {X₁ : ℕ → Prop}
    (h : ComputesNot w b S x z X₁ L) : L * (L - 18) < 256 * (Fintype.card V - 1) :=
  two_runs hw hz (Subset.refl S) h

end VaryingLatencyNot
