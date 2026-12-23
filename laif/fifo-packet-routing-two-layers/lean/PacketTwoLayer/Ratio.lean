import PacketTwoLayer.Main

/-!
# The ratio 7/5 for every two-layer instance

`three_mul_makespan_le` gives `3 C ≤ 4 C' + 1` for a UFR equilibrium with makespan `C` and a state with makespan
`C'` and the same number of players. This implies `5 C ≤ 7 C'` for `C' ≠ 2`, but allows `C = 3` for `C' = 2`.

If `C' = 2`, the cut bound at the times 1 and 2 shows that each layer has at least as many edges of transit time 1
as there are players. So every player finds such an edge that no player before her uses, in both layers. In a UFR
equilibrium she then reaches `v₁` by time 1 and the sink by time 2, and `C ≤ 2`.
-/

namespace PacketTwoLayer

open Finset

/-- If the transit times `w` are at least 1 and `n ≤ ∑ g < m, (2 - w g)`, then at least `n` of the `m` edges have
transit time 1, and one of them is used by none of the players `0, …, i - 1`, for every `i < n`. -/
theorem exists_unused_edge {m n : ℕ} {w : ℕ → ℕ} (f : ℕ → ℕ) (hw : ∀ g < m, 1 ≤ w g)
    (hn : n ≤ ∑ g ∈ range m, (2 - w g)) {i : ℕ} (hi : i < n) :
    ∃ g < m, w g = 1 ∧ ∀ j < i, f j ≠ g := by
  have hS : n ≤ ((range m).filter (fun g => w g = 1)).card := by
    rw [Finset.card_filter]
    refine hn.trans (Finset.sum_le_sum fun g hg => ?_)
    have := hw g (Finset.mem_range.mp hg)
    split_ifs <;> omega
  have hI : ((range i).image f).card ≤ i := Finset.card_image_le.trans (Finset.card_range i).le
  have hlt : ((range i).image f).card < ((range m).filter (fun g => w g = 1)).card := by omega
  obtain ⟨g, hg, hng⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_filter, Finset.mem_range] at hg
  exact ⟨g, hg.1, hg.2, fun j hj he => hng (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, he⟩)⟩

/-- An edge of layer 2 that no player before `i` uses is free from time 0 on. -/
theorem Eqm.NF_eq_zero {n nA : ℕ} {aF : ℕ → ℕ} {D : BData} {e f α : ℕ → ℕ} {NF : ℕ → ℕ → ℕ}
    (E : Eqm n nA aF D e f α NF) {g : ℕ} :
    ∀ i ≤ n, (∀ j < i, f j ≠ g) → NF i g = 0 := by
  intro i
  induction i with
  | zero => exact fun _ _ => E.NF_zero g
  | succ i ih =>
    intro hi h
    rw [E.NF_succ i (by omega) g, if_neg (Ne.symm (h i (Nat.lt_succ_self i)))]
    exact ih (by omega) (fun j hj => h j (by omega))

/-- The sum over the edges of a layer of `y - τ` is 0 if all transit times `τ` are at least `y`. -/
theorem sum_sub_eq_zero {m y : ℕ} {w : ℕ → ℕ} (h : ∀ g < m, y ≤ w g) : ∑ g ∈ range m, (y - w g) = 0 :=
  Finset.sum_eq_zero fun g hg => Nat.sub_eq_zero_of_le (h g (Finset.mem_range.mp hg))

/-- If some state has makespan 2, then every UFR equilibrium with the same number of players has makespan at
most 2. -/
theorem makespan_le_two (a b : List ℕ) (ha : ∀ x ∈ a, 1 ≤ x) (hb : ∀ x ∈ b, 1 ≤ x)
    (ps qs : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, p.1 < a.length ∧ p.2 < b.length)
    (hqs : ∀ p ∈ qs, p.1 < a.length ∧ p.2 < b.length) (hlen : qs.length = ps.length) (h : UFR a b ps)
    (hne : ps ≠ []) (h2 : makespan a b qs = 2) : makespan a b ps ≤ 2 := by
  have ha' : ∀ x < a.length, 1 ≤ a.getD x 0 := fun x hx => by
    rw [getD_of_lt _ hx]; exact ha _ (List.getElem_mem _)
  have hb' : ∀ g < b.length, 1 ≤ b.getD g 0 := fun g hg => by
    rw [getD_of_lt _ hg]; exact hb _ (List.getElem_mem _)
  -- the cuts at the times 2 and 1
  have hcutA : ps.length ≤ ∑ x ∈ range a.length, (2 - a.getD x 0) := by
    have hc := opt_cut a b qs hqs 2
    rw [h2, hlen] at hc
    have hc' : ps.length ≤ ∑ x ∈ range a.length, (2 - a.getD x 0) +
        ∑ g ∈ range b.length, (1 - b.getD g 0) := hc
    rwa [sum_sub_eq_zero (y := 1) (w := fun g => b.getD g 0) hb', add_zero] at hc'
  have hcutB : ps.length ≤ ∑ g ∈ range b.length, (2 - b.getD g 0) := by
    have hc := opt_cut a b qs hqs 1
    rw [h2, hlen] at hc
    have hc' : ps.length ≤ ∑ x ∈ range a.length, (1 - a.getD x 0) +
        ∑ g ∈ range b.length, (2 - b.getD g 0) := hc
    rwa [sum_sub_eq_zero (y := 1) (w := fun x => a.getD x 0) ha', zero_add] at hc'
  -- the structure of the equilibrium
  have hn : 0 < ps.length := List.length_pos_iff.mpr hne
  have hb0 : 0 < b.length := lt_of_le_of_lt (Nat.zero_le _) (valid_getD hps hn).2
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (range b.length) (fun g => b.getD g 0)
    ⟨0, Finset.mem_range.mpr hb0⟩
  let D : BData := ⟨b.length, fun g => b.getD g 0, b.getD g₀ 0, g₀, Finset.mem_range.mp hg₀, rfl,
    fun g hg => hmin g (Finset.mem_range.mpr hg)⟩
  obtain ⟨E, _, hl2, hβ⟩ := eqm_of_UFR a b ps hps h D rfl rfl
  have hne2 : (times a b ps).2 ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hl2
    omega
  obtain ⟨m, hm, hmC⟩ := exists_getD_eq_foldl_max _ hne2
  rw [hl2] at hm
  have hC : makespan a b ps = (times a b ps).2.getD m 0 := hmC.symm
  -- the last player finds an unused edge of transit time 1 in both layers
  obtain ⟨x, hx, hx1, hxu⟩ := exists_unused_edge (fun i => (ps.map Prod.fst).getD i 0) ha' hcutA hm
  obtain ⟨g, hg, hg1, hgu⟩ := exists_unused_edge (fun i => (ps.map Prod.snd).getD i 0) hb' hcutB hm
  have hcnt : cnt (fun i => (ps.map Prod.fst).getD i 0) m x = 0 := by
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j hj => hxu j (Finset.mem_range.mp hj)
  have hα : (times a b ps).1.getD m 0 ≤ 1 := by
    have ht : (times a b ps).1.getD m 0 ≤
        a.getD x 0 + cnt (fun i => (ps.map Prod.fst).getD i 0) m x := E.α_le m hm x hx
    have hx1' : a.getD x 0 = 1 := hx1
    omega
  have hNF : NF b (times a b ps).1 (ps.map Prod.snd) m g ≤ 1 := by
    rw [E.NF_eq_zero m hm.le hgu]
    exact Nat.zero_le 1
  have hDg : D.w g ≤ 1 := hg1.le
  rw [hC, hβ m hm]
  exact (E.lat m hm g hg).trans (Nat.add_le_add (max_le hα hNF) hDg)

/-- **The price of anarchy of two-layer instances is at most 7/5.** For every two-layer instance with transit times
at least 1, every UFR equilibrium `ps` and every state `qs` with the same number of players,
`5 C(ps) ≤ 7 C(qs)`. -/
theorem five_mul_makespan_le (a b : List ℕ) (ha : ∀ x ∈ a, 1 ≤ x) (hb : ∀ x ∈ b, 1 ≤ x)
    (ps qs : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, p.1 < a.length ∧ p.2 < b.length)
    (hqs : ∀ p ∈ qs, p.1 < a.length ∧ p.2 < b.length) (hlen : qs.length = ps.length) (h : UFR a b ps) :
    5 * makespan a b ps ≤ 7 * makespan a b qs := by
  by_cases hne : ps = []
  · subst hne
    rw [makespan_nil]
    omega
  have h3 := three_mul_makespan_le a b ha hb ps qs hps hqs hlen h
  have hn : 0 < ps.length := List.length_pos_iff.mpr hne
  -- no player arrives before time 2
  have hge : 2 ≤ makespan a b qs := by
    by_contra hlt
    have hcut : qs.length ≤ ∑ x ∈ range a.length, (1 - a.getD x 0) +
        ∑ g ∈ range b.length, (makespan a b qs + 1 - 1 - b.getD g 0) := opt_cut a b qs hqs 1
    have hA : ∑ x ∈ range a.length, (1 - a.getD x 0) = 0 :=
      sum_sub_eq_zero (w := fun x => a.getD x 0) fun x hx => by
        change 1 ≤ a.getD x 0
        rw [getD_of_lt _ hx]
        exact ha _ (List.getElem_mem _)
    have hB : ∑ g ∈ range b.length, (makespan a b qs + 1 - 1 - b.getD g 0) = 0 :=
      sum_sub_eq_zero (w := fun g => b.getD g 0) fun g hg => by
        have : 1 ≤ b.getD g 0 := by
          rw [getD_of_lt _ hg]
          exact hb _ (List.getElem_mem _)
        change makespan a b qs + 1 - 1 ≤ b.getD g 0
        omega
    omega
  by_cases h2 : makespan a b qs = 2
  · have := makespan_le_two a b ha hb ps qs hps hqs hlen h hne h2
    omega
  · omega

end PacketTwoLayer
