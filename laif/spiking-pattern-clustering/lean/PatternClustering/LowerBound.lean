import PatternClustering.Run
import PatternClustering.Cover

/-!
# Some dependence on the number of inputs is necessary

A network with `N` neurons beside its `n` inputs keeps its output while the same pattern is shown, and changes it
when a pattern of relative distance at least `Δ ≤ 3 / 4` follows, each with probability at least `3 / 4`.
Then `log n = O(N ^ 2 log N + N log t)`, where `t` is the number of rounds for which the second pattern is shown.
-/

namespace PatternClustering

open Finset Equiv

variable {N n M : ℕ}

/-- The pattern of the first `a` inputs in the order `σ`, among the inputs selected by `e`. -/
def pat (e : Fin M ↪ Fin n) (σ : Perm (Fin M)) (a : ℕ) : Finset (Fin n) :=
  (univ.filter fun j : Fin M => j.1 < a).map (σ.toEmbedding.trans e)

theorem card_pat (e : Fin M ↪ Fin n) (σ : Perm (Fin M)) {a : ℕ} (ha : a ≤ M) : (pat e σ a).card = a := by
  rw [pat, card_map, card_lt ha]

theorem pat_mono (e : Fin M ↪ Fin n) (σ : Perm (Fin M)) {a b : ℕ} (hab : a ≤ b) : pat e σ a ⊆ pat e σ b := by
  refine map_subset_map.2 fun j hj => ?_
  rw [mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.trans_le hab⟩

theorem sum_pat (e : Fin M ↪ Fin n) (σ : Perm (Fin M)) (a : ℕ) (g : Fin n → ℝ) :
    ∑ j ∈ pat e σ a, g j = wt (fun j => g (e j)) σ a := by
  rw [pat, sum_map, wt, sum_filter]
  rfl

/-- Input of `u` from the other neurons. -/
def Net.inner (G : Net N n) (s : Fin N → Bool) (u : Fin N) : ℝ := ∑ v, if s v then G.syn u v else 0

/-- The values at which the neuron `u` switches, if the weights of the used inputs have the sign `τ`. -/
def Net.thr (G : Net N n) (τ : ℝ) (u : Fin N) : Set ℝ := {c | ∃ s, c = τ * (G.bias u - G.inner s u)}

theorem abs_sigmoid_sign {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (x y : ℝ) :
    |Real.sigmoid (τ * x) - Real.sigmoid (τ * y)| = |Real.sigmoid x - Real.sigmoid y| := by
  rcases hτ with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, Real.sigmoid_neg, Real.sigmoid_neg, ← abs_neg]
    congr 1
    ring

/-- If the index `i` is good for `u`, then `u` fires with almost the same probability after both patterns. -/
theorem fire_close (G : Net N n) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (e : Fin M ↪ Fin n)
    (hw : ∀ u j, 0 ≤ τ * G.inp u (e j)) (σ : Perm (Fin M)) {ε : ℝ} (hε : 0 < ε) {a b : ℕ} (hab : a ≤ b) (u : Fin N)
    (hG : Good (G.thr τ u) (G.lam * Real.log (1 / ε)) (4 * G.lam * ε) (wt (fun j => τ * G.inp u (e j)) σ a)
      (wt (fun j => τ * G.inp u (e j)) σ b)) (s : Fin N → Bool) :
    |G.fire (pat e σ a) s u - G.fire (pat e σ b) s u| ≤ ε := by
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hc : τ * (G.bias u - G.inner s u) ∈ G.thr τ u := ⟨s, rfl⟩
  have h := Good.close G.lam_pos hε (wt_nonneg (hw u) σ a) (wt_mono (hw u) σ hab) hG hc
  have key : ∀ k : ℕ, G.fire (pat e σ k) s u =
      Real.sigmoid (τ * ((wt (fun j => τ * G.inp u (e j)) σ k - τ * (G.bias u - G.inner s u)) / G.lam)) := by
    intro k
    have h1 : wt (fun j => τ * G.inp u (e j)) σ k = τ * ∑ j ∈ pat e σ k, G.inp u j := by
      rw [← sum_pat e σ k (fun j => τ * G.inp u j), mul_sum]
    have h2 : G.pot (pat e σ k) s u = ∑ j ∈ pat e σ k, G.inp u j + G.inner s u - G.bias u := rfl
    unfold Net.fire
    rw [h1, h2]
    congr 1
    rw [mul_div_assoc']
    congr 1
    linear_combination (-(∑ j ∈ pat e σ k, G.inp u j) + G.bias u - G.inner s u) * hττ
  rw [key a, key b, abs_sigmoid_sign hτ, abs_sub_comm]
  exact h

/-- Bound for the number of scales of `N` neurons. -/
def scales (N : ℕ) : ℕ := 2 * (N + 1) * (Nat.log 2 (N + 1) + 3)

/-- If the number `m` of indices is large, some order and some index are good for all neurons. -/
theorem exists_good (G : Net N n) {τ : ℝ} (e : Fin M ↪ Fin n) (hw : ∀ u j, 0 ≤ τ * G.inp u (e j)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {J : ℕ} (hJ : 0 < J) (hJε : Real.log (1 / ε) ≤ ε * 2 ^ J) {m : ℕ} (hm : 4 ^ m ≤ M)
    (hlarge : N * ((J + 2 * scales N) * (8 / 3 : ℝ)) < m) :
    ∃ σ : Perm (Fin M), ∃ i < m, ∀ u, Good (G.thr τ u) (G.lam * Real.log (1 / ε)) (4 * G.lam * ε)
      (wt (fun j => τ * G.inp u (e j)) σ (4 ^ i)) (wt (fun j => τ * G.inp u (e j)) σ (4 ^ (i + 1))) := by
  classical
  have hlam := G.lam_pos
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε).2 hε1)
  set γ := G.lam * Real.log (1 / ε) with hγ
  set θ := 4 * G.lam * ε with hθ
  have hγ0 : 0 < γ := mul_pos hlam hlog
  have hθ0 : 0 < θ := by positivity
  have h4 : 4 * γ ≤ θ * 2 ^ J := by
    calc 4 * γ = 4 * G.lam * Real.log (1 / ε) := by rw [hγ]; ring
      _ ≤ 4 * G.lam * (ε * 2 ^ J) := by gcongr
      _ = θ * 2 ^ J := by rw [hθ]; ring
  have hu : ∀ u : Fin N, ∑ σ : Perm (Fin M), ∑ i ∈ range m,
      (if Good (G.thr τ u) γ θ (wt (fun j => τ * G.inp u (e j)) σ (4 ^ i))
        (wt (fun j => τ * G.inp u (e j)) σ (4 ^ (i + 1))) then (0 : ℝ) else 1) ≤
      (J + 2 * scales N) * (8 / 3 * (M.factorial : ℝ)) := by
    intro u
    let A : Finset ℝ := (univ.image fun s : Fin N → Bool => τ * (G.bias u - G.inner s u) + γ).filter fun a => 4 * γ < a
    have hA : ∀ a ∈ A, 0 < a := fun a ha => by linarith [(mem_filter.1 ha).2]
    obtain ⟨r, v, h1, h2, h3⟩ := exists_cover A hA
    have hr : r ≤ scales N := by
      refine (lt_of_two_pow_le (Nat.succ_pos N) (two_pow_le_of_sums (τ * G.bias u + γ) (fun v => -(τ * G.syn u v)) v
        (fun q hq => ?_) (fun q hq => hA _ (h1 q hq)) h2)).le
      obtain ⟨s, -, hs⟩ := mem_image.1 (mem_filter.1 (h1 q hq)).1
      refine ⟨univ.filter fun v => s v = true, ?_⟩
      rw [← hs, sum_neg_distrib, ← mul_sum, sum_filter, Net.inner]
      ring
    have h5 := sum_bad_le (hw u) (S := G.thr τ u) hγ0 hθ0 hJ h4 (fun q hq => hA _ (h1 q hq)) (by
      rintro c ⟨s, rfl⟩ hc
      exact h3 _ (mem_filter.2 ⟨mem_image.2 ⟨s, mem_univ _, rfl⟩, hc⟩)) hm
    refine h5.trans ?_
    have : (r : ℝ) ≤ scales N := by exact_mod_cast hr
    gcongr
  by_contra hno
  push_neg at hno
  have h6 : (m : ℝ) * M.factorial ≤ ∑ σ : Perm (Fin M), ∑ i ∈ range m, ∑ u : Fin N,
      (if Good (G.thr τ u) γ θ (wt (fun j => τ * G.inp u (e j)) σ (4 ^ i))
        (wt (fun j => τ * G.inp u (e j)) σ (4 ^ (i + 1))) then (0 : ℝ) else 1) := by
    calc (m : ℝ) * M.factorial = ∑ _σ : Perm (Fin M), ∑ _i ∈ range m, (1 : ℝ) := by
          rw [sum_const, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, card_range, nsmul_eq_mul,
            nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine sum_le_sum fun σ _ => sum_le_sum fun i hi => ?_
          obtain ⟨u, hbad⟩ := hno σ i (mem_range.1 hi)
          have h7 := single_le_sum (f := fun u : Fin N =>
            (if Good (G.thr τ u) γ θ (wt (fun j => τ * G.inp u (e j)) σ (4 ^ i))
              (wt (fun j => τ * G.inp u (e j)) σ (4 ^ (i + 1))) then (0 : ℝ) else 1))
            (fun u _ => by split_ifs <;> norm_num) (mem_univ u)
          simp only [if_neg hbad] at h7
          exact h7
  have h8 : ∑ σ : Perm (Fin M), ∑ i ∈ range m, ∑ u : Fin N,
      (if Good (G.thr τ u) γ θ (wt (fun j => τ * G.inp u (e j)) σ (4 ^ i))
        (wt (fun j => τ * G.inp u (e j)) σ (4 ^ (i + 1))) then (0 : ℝ) else 1) ≤
      N * ((J + 2 * scales N) * (8 / 3 * (M.factorial : ℝ))) := by
    rw [sum_congr rfl fun σ _ => sum_comm, sum_comm]
    refine (sum_le_sum fun u _ => hu u).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h9 : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
  have h10 := mul_lt_mul_of_pos_right hlarge h9
  have h11 := h6.trans h8
  linarith

open Classical in
/-- The network keeps its output with probability `1 - δ` if the pattern `X` is shown for `t + t'` rounds: the
output after `t` rounds is that after `t + t'` rounds. It changes the output with probability `1 - δ` if `X` is shown
for `t` rounds and then for `t'` rounds a pattern `Y` with relative distance at least `Δ` from `X`. This is what a
network for the clustering problem does if every pattern is its own centre. -/
structure Separates {O : Type*} (G : Net N n) (out : (Fin N → Bool) → O) (s₀ : Fin N → Bool) (t t' : ℕ)
    (Δ δ : ℝ) : Prop where
  same : ∀ X : Finset (Fin n), X.Nonempty →
    1 - δ ≤ G.run X t (fun s => G.run X t' (fun s' => if out s' = out s then 1 else 0) s) s₀
  diff : ∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → Δ * (max X.card Y.card : ℕ) ≤ ((X \ Y ∪ Y \ X).card : ℝ) →
    1 - δ ≤ G.run X t (fun s => G.run Y t' (fun s' => if out s' = out s then 0 else 1) s) s₀

/-- At least half of the inputs have weights of the same sign. -/
theorem exists_sign (G : Net N n) (hs : ∀ j, (∀ u, 0 ≤ G.inp u j) ∨ ∀ u, G.inp u j ≤ 0) (hM : 2 * M ≤ n) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ e : Fin M ↪ Fin n, ∀ u j, 0 ≤ τ * G.inp u (e j) := by
  classical
  have emb : ∀ P : Finset (Fin n), M ≤ P.card → ∃ e : Fin M ↪ Fin n, ∀ j, e j ∈ P := by
    intro P hP
    exact ⟨(Fin.castLEEmb hP).trans (P.orderEmbOfFin rfl).toEmbedding, fun j => P.orderEmbOfFin_mem rfl _⟩
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => ∀ u, 0 ≤ G.inp u j)
  rw [card_univ, Fintype.card_fin] at hc
  by_cases h : M ≤ (univ.filter fun j : Fin n => ∀ u, 0 ≤ G.inp u j).card
  · obtain ⟨e, he⟩ := emb _ h
    exact ⟨1, Or.inl rfl, e, fun u j => by rw [one_mul]; exact (mem_filter.1 (he j)).2 u⟩
  · obtain ⟨e, he⟩ := emb (univ.filter fun j : Fin n => ¬ ∀ u, 0 ≤ G.inp u j) (by omega)
    refine ⟨-1, Or.inr rfl, e, fun u j => ?_⟩
    have h1 := ((hs (e j)).resolve_left (mem_filter.1 (he j)).2) u
    linarith

/-- **Theorem 7.** If a network with `N` neurons separates patterns of relative distance `Δ ≤ 3 / 4` with error
`δ ≤ 1 / 4`, then every `m` with `2 * 4 ^ m ≤ n`, so also `m = ⌊log₄ (n / 2)⌋`, is at most
`8 / 3 * N * (2 * ⌈log₂ (16 N t')⌉ + 2 * scales N)`, which is `O(N ^ 2 log N + N log t')`. -/
theorem lower_bound {O : Type*} (G : Net N n) (hs : ∀ j, (∀ u, 0 ≤ G.inp u j) ∨ ∀ u, G.inp u j ≤ 0)
    (out : (Fin N → Bool) → O) (s₀ : Fin N → Bool) {t t' : ℕ} {Δ δ : ℝ} (hN : 0 < N) (ht : 0 < t')
    (hΔ : Δ ≤ 3 / 4) (hδ : δ ≤ 1 / 4) (h : Separates G out s₀ t t' Δ δ) {m : ℕ} (hm : 2 * 4 ^ m ≤ n) :
    (m : ℝ) ≤ 8 / 3 * N * (2 * Nat.clog 2 (16 * N * t') + 2 * scales N) := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨τ, hτ, e, hw⟩ := exists_sign (M := 4 ^ m) G hs hm
  have hK : 16 ≤ 16 * N * t' := by nlinarith [Nat.mul_pos hN ht]
  have hKr : (16 : ℝ) ≤ 16 * N * t' := by exact_mod_cast hK
  have hpow : 16 * N * t' ≤ 2 ^ Nat.clog 2 (16 * N * t') := Nat.le_pow_clog (by norm_num) _
  have hJ : 0 < 2 * Nat.clog 2 (16 * N * t') := by
    have := Nat.clog_pos (b := 2) (n := 16 * N * t') (by norm_num) (by omega)
    omega
  have hpr : (16 * N * t' : ℝ) ≤ 2 ^ Nat.clog 2 (16 * N * t') := by exact_mod_cast hpow
  generalize Nat.clog 2 (16 * N * t') = L at hJ hpr hlt
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (16 * N * t') := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) < 16 * N * t' := by linarith
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε < 1 := by rw [hεdef, div_lt_one hK0]; linarith
  have hlog : Real.log (1 / ε) ≤ ε * 2 ^ (2 * L) := by
    have e1 : 1 / ε = 16 * N * t' := by rw [hεdef, one_div_one_div]
    have e2 : (2 : ℝ) ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
    rw [e1, e2, hεdef]
    calc Real.log (16 * N * t') ≤ 16 * N * t' := by linarith [Real.log_le_sub_one_of_pos hK0]
      _ = 1 / (16 * N * t') * ((16 * N * t') * (16 * N * t')) := by field_simp
      _ ≤ 1 / (16 * N * t') * (2 ^ L * 2 ^ L) := by gcongr
  obtain ⟨σ, i, hi, hgood⟩ := exists_good G e hw hε hε1 hJ hlog le_rfl (by push_cast; linarith)
  have hi1 : 4 ^ (i + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hi
  have hi0 : 4 ^ i ≤ 4 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i)
  have cX : (pat e σ (4 ^ i)).card = 4 ^ i := card_pat e σ (hi0.trans hi1)
  have cY : (pat e σ (4 ^ (i + 1))).card = 4 ^ (i + 1) := card_pat e σ hi1
  have hsub : pat e σ (4 ^ i) ⊆ pat e σ (4 ^ (i + 1)) := pat_mono e σ hi0
  have hclose : ∀ s u, |G.fire (pat e σ (4 ^ i)) s u - G.fire (pat e σ (4 ^ (i + 1))) s u| ≤ ε :=
    fun s u => fire_close G hτ e hw σ hε hi0 u (hgood u) s
  generalize pat e σ (4 ^ i) = X at cX hsub hclose
  generalize pat e σ (4 ^ (i + 1)) = Y at cY hsub hclose
  have p4 : 0 < 4 ^ i := by positivity
  have hX : X.Nonempty := card_pos.1 (by omega)
  have hY : Y.Nonempty := card_pos.1 (by omega)
  have h1 := h.same X hX
  have h2 := h.diff X Y hX hY (by
    have e1 : X \ Y = ∅ := sdiff_eq_empty_iff_subset.2 hsub
    have e2 : (Y \ X).card = 3 * 4 ^ i := by
      have := card_sdiff_add_card_eq_card hsub
      rw [cX, cY, pow_succ] at this
      omega
    rw [e1, empty_union, e2, cX, cY, max_eq_right hi0, pow_succ]
    push_cast
    have : (0 : ℝ) < 4 ^ i := by positivity
    nlinarith)
  have h3 : ∀ s, G.run X t' (fun s' => if out s' = out s then (1 : ℝ) else 0) s +
      G.run Y t' (fun s' => if out s' = out s then (0 : ℝ) else 1) s ≤ 9 / 8 := by
    intro s
    have h4 := Net.run_close (G := G) hclose (f := fun s' => if out s' = out s then (1 : ℝ) else 0)
      (fun s' => by split_ifs <;> norm_num) t' s
    have h5 := Net.run_add (G := G) Y (fun s' => if out s' = out s then (1 : ℝ) else 0)
      (fun s' => if out s' = out s then (0 : ℝ) else 1) t' s
    have h6 : (fun s' => (if out s' = out s then (1 : ℝ) else 0) + if out s' = out s then (0 : ℝ) else 1) =
        fun _ : Fin N → Bool => (1 : ℝ) := by
      funext s'; split_ifs <;> norm_num
    rw [h6, Net.run_const] at h5
    have h7 : 2 * N * ε * t' = 1 / 8 := by
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have : (t' : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [hεdef]; field_simp; norm_num
    rw [h7] at h4
    linarith [(abs_le.1 h4).2]
  have h8 := Net.run_mono (G := G) X h3 t s₀
  rw [Net.run_const, Net.run_add] at h8
  linarith

/-- The hypotheses can hold for every number of inputs: `n` neurons that copy the inputs separate all patterns. -/
theorem exists_separates (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (s₀ : Fin n → Bool) :
    ∃ G : Net n n, (∀ j, (∀ u, 0 ≤ G.inp u j) ∨ ∀ u, G.inp u j ≤ 0) ∧ Separates G id s₀ 1 1 Δ (1 / 4) := by
  classical
  have hk : (1 : ℝ) < 8 * (n + 1) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (8 * (n + 1)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.log_pos hk
  let G : Net n n := ⟨1 / x, by positivity, fun u j => if u = j then 2 else 0, fun _ _ => 0, fun _ => 1⟩
  have hp : (7 / 8 : ℝ) ≤ Real.sigmoid x ^ n := by
    have h1 : 1 - 1 / (8 * (n + 1) : ℝ) ≤ Real.sigmoid x := by
      have h2 := sigmoid_le_exp (-x)
      rw [Real.sigmoid_neg, Real.exp_neg, hx, Real.exp_log (by linarith), ← hx, ← one_div] at h2
      linarith
    have h3 : 1 / (8 * (n + 1) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h4 := one_add_mul_le_pow (a := -(1 / (8 * (n + 1) : ℝ))) (by linarith) n
    have h5 : (n : ℝ) * (1 / (8 * (n + 1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc (7 / 8 : ℝ) ≤ 1 + n * -(1 / (8 * (n + 1))) := by linarith
      _ ≤ (1 + -(1 / (8 * (n + 1) : ℝ))) ^ n := h4
      _ ≤ Real.sigmoid x ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
  have hstep : ∀ (X : Finset (Fin n)) (s : Fin n → Bool), 7 / 8 ≤ G.step X s (fun u => decide (u ∈ X)) := by
    intro X s
    refine hp.trans (le_of_eq ?_)
    unfold Net.step
    rw [prod_congr rfl (g := fun _ => Real.sigmoid x) fun u _ => ?_, prod_const, card_univ, Fintype.card_fin]
    have hpot : G.pot X s u = if u ∈ X then 1 else -1 := by
      simp only [G, Net.pot]
      rw [sum_ite_eq]
      split_ifs <;> simp <;> norm_num
    by_cases hu : u ∈ X
    · have e1 : G.fire X s u = Real.sigmoid x := by
        unfold Net.fire; rw [hpot, if_pos hu]; congr 1; simp [G]
      rw [e1]; simp [bern, hu]
    · have e1 : G.fire X s u = 1 - Real.sigmoid x := by
        unfold Net.fire; rw [hpot, if_neg hu, ← Real.sigmoid_neg]; congr 1; simp [G]
      rw [e1]; simp [bern, hu]
  have hone : ∀ (X : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) (s : Fin n → Bool), (∀ s, 0 ≤ f s) →
      7 / 8 * f (fun u => decide (u ∈ X)) ≤ G.run X 1 f s := by
    intro X f s hf
    have h1 := single_le_sum (f := fun s' => G.step X s s' * f s')
      (fun s' _ => mul_nonneg (Net.step_nonneg X s s') (hf s')) (mem_univ (fun u => decide (u ∈ X)))
    refine (mul_le_mul_of_nonneg_right (hstep X s) (hf _)).trans ?_
    simpa only [Net.run] using h1
  have hnn : ∀ (Y : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) (s : Fin n → Bool), (∀ s, 0 ≤ f s) → 0 ≤ G.run Y 1 f s := by
    intro Y f s hf
    have h1 := Net.run_mono (G := G) Y hf 1 s
    rwa [Net.run_const] at h1
  refine ⟨G, fun j => Or.inl fun u => by simp only [G]; split_ifs <;> norm_num, ⟨fun X _ => ?_, fun X Y hX _ hd => ?_⟩⟩
  · have h0 : ∀ s s' : Fin n → Bool, (0 : ℝ) ≤ if id s' = id s then 1 else 0 := fun s s' => by split_ifs <;> norm_num
    have h1 := hone X (fun s => G.run X 1 (fun s' => if id s' = id s then (1 : ℝ) else 0) s) s₀
      (fun s => hnn X _ s (h0 s))
    have h2 := hone X (fun s' => if id s' = id (fun u => decide (u ∈ X)) then (1 : ℝ) else 0)
      (fun u => decide (u ∈ X)) (h0 _)
    rw [if_pos rfl] at h2
    have h3 : (1 : ℝ) - 1 / 4 ≤ G.run X 1 (fun s => G.run X 1 (fun s' => if id s' = id s then (1 : ℝ) else 0) s) s₀ :=
      le_trans (le_trans (by norm_num : (1 : ℝ) - 1 / 4 ≤ 7 / 8 * (7 / 8 * 1))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))) h1
    convert h3
  · have h0 : ∀ s s' : Fin n → Bool, (0 : ℝ) ≤ if id s' = id s then 0 else 1 := fun s s' => by split_ifs <;> norm_num
    have hne : id (fun u => decide (u ∈ Y)) ≠ id (fun u => decide (u ∈ X)) := by
      intro hEq
      have hXY : X = Y := by
        ext u
        have h3 := congrFun hEq u
        simp only [id, decide_eq_decide] at h3
        exact h3.symm
      subst hXY
      have e0 : X \ X ∪ X \ X = ∅ := by simp
      rw [e0, card_empty, max_self, Nat.cast_zero] at hd
      have h4 : (0 : ℝ) < X.card := by exact_mod_cast card_pos.2 hX
      nlinarith [mul_pos hΔ h4]
    have h1 := hone X (fun s => G.run Y 1 (fun s' => if id s' = id s then (0 : ℝ) else 1) s) s₀
      (fun s => hnn Y _ s (h0 s))
    have h2 := hone Y (fun s' => if id s' = id (fun u => decide (u ∈ X)) then (0 : ℝ) else 1)
      (fun u => decide (u ∈ X)) (h0 _)
    rw [if_neg hne] at h2
    have h3 : (1 : ℝ) - 1 / 4 ≤ G.run X 1 (fun s => G.run Y 1 (fun s' => if id s' = id s then (0 : ℝ) else 1) s) s₀ :=
      le_trans (le_trans (by norm_num : (1 : ℝ) - 1 / 4 ≤ 7 / 8 * (7 / 8 * 1))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))) h1
    convert h3


end PatternClustering
