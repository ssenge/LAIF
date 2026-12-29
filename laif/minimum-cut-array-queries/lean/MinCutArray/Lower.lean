import MinCutArray.Sparse
import MinCutArray.Five

/-!
# Lower bounds for all densities and for finding the cut

Theorems 3 and 4 of the README. The degree bound for exact counting `CountDegree` is the polynomial method
hypothesis, and `ConnectivityBound` is the connectivity lower bound of [2].
-/

open Finset

namespace MinCutArray

section Defs

variable {V : Type} [Fintype V] [DecidableEq V] {T : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- The graph has at most `M` edges: at most `2M` ordered pairs carry a positive weight. -/
def WGraph.EdgesAtMost (G : WGraph V) (M : ℕ) : Prop :=
  (univ.filter fun p : V × V => G.w p.1 p.2 ≠ 0).card ≤ 2 * M

/-- The algorithm computes the weight of a minimum cut with probability at least `2/3` on all graphs with at most
`M` edges and weights between `1` and `τ`. -/
def QAlg.ComputesOn (q : QAlg V T S) (τ M : ℕ) : Prop :=
  ∀ (G : WGraph V) (a : AdjArray V) (m : ℕ), G.RatioAtMost τ → G.EdgesAtMost M → G.Represents a →
    G.IsMinCut m → 2 / 3 ≤ q.prob a (· = m)

theorem QAlg.Computes.computesOn {q : QAlg V T S} {τ : ℕ} (h : q.Computes τ) (M : ℕ) : q.ComputesOn τ M :=
  fun G a m h1 _ h3 h4 => h G a m h1 h3 h4

/-- `X` is a shore of a minimum cut. -/
def WGraph.IsShore (G : WGraph V) (X : Finset V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ Y : Finset V, Y.Nonempty → Yᶜ.Nonempty → G.cut X ≤ G.cut Y

open Classical in
/-- The algorithm outputs a shore of a minimum cut with probability at least `2/3` on all graphs with weights
between `1` and `τ`. The outcome `n` is read as the set of vertices `dec n`. -/
def QAlg.ComputesShores (q : QAlg V T S) (τ : ℕ) (dec : ℕ → Finset V) : Prop :=
  ∀ (G : WGraph V) (a : AdjArray V), G.RatioAtMost τ → G.Represents a →
    2 / 3 ≤ q.prob a (fun n => G.IsShore (dec n))

end Defs

/-- The connectivity lower bound of [2] in the form used here: computing the minimum cut weight of simple graphs on
`n` vertices with at most `2n` edges takes `Ω(n)` adjacency array queries. -/
def ConnectivityBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (T : ℕ) (S : Type) [Fintype S] [DecidableEq S]
    (q : QAlg V T S), q.ComputesOn 1 (2 * Fintype.card V) → c * (Fintype.card V : ℝ) ≤ T + 1

variable {T : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- The degree argument on the sparse family with circulant degree `2r`. -/
theorem sparse_bound {c : ℝ} (hc0 : 0 < c) (hdeg : CountDegreeWith c) (t τ r M : ℕ) [NeZero t]
    (q : QAlg (Vx t) T S) (hr : 2 * r < t) (hτ : 1 ≤ τ) (hτt : τ ≤ t) (hτr : 2 ≤ τ * r)
    (hM : 4 * t * (2 * r) ≤ M) (hq : q.ComputesOn τ M) :
    c / 2 * ((r : ℝ) * Real.sqrt t * Real.sqrt τ) ≤ T := by
  set k := τ * r - 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hcard : Fintype.card (SCell t r) = t * (2 * r) := by simp [ZMod.card]
  have hN : 2 * k + 1 ≤ t * (2 * r) := by
    have : τ * r ≤ t * r := Nat.mul_le_mul_right _ hτt
    have : t * (2 * r) = 2 * (t * r) := by ring
    omega
  have h2 : τ * (2 * r) = 2 * (τ * r) := by ring
  let L := slisting (t := t) (r := r) τ hτ hr
  let P : ℕ → Prop := fun n => 2 * k ≤ n
  have hmc : ∀ x : SCell t r → Bool, swtX x ≤ k + 1 → 2 / 3 ≤ q.prob (L.arr x) (· = 2 * swtX x) := by
    intro x hx
    refine hq (sgraph τ hr x) (L.arr x) _ (sgraph_ratio τ hτ hr x) ?_ (L.represents x)
      (sIsMinCut τ hr hτt x (by omega))
    exact (sgraph_edges τ hτ hr x).trans (by omega)
  have hbound := L.degree_bound hdeg q P k hk1 (by rw [hcard]; exact hN)
    (by
      intro x hx
      have hx' : swtX x = k + 1 := hx
      refine (hmc x hx'.le).trans (q.prob_mono _ _ _ ?_)
      intro n hn
      show 2 * k ≤ n
      omega)
    (by
      intro x hx
      have hx' : swtX x + 1 = k := hx
      have h1 := hmc x (by omega)
      have h3 := q.prob_add_le (L.arr x) P (· = 2 * swtX x) (by
        intro n hn hn'
        have : 2 * k ≤ n := hn
        omega)
      linarith)
  rw [hcard] at hbound
  have hsq : (r : ℝ) * Real.sqrt t * Real.sqrt τ ≤ Real.sqrt (((t * (2 * r) : ℕ) : ℝ) * k) := by
    apply Real.le_sqrt_of_sq_le
    have hs1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt (Nat.cast_nonneg _)
    have hs2 : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt (Nat.cast_nonneg _)
    rw [mul_pow, mul_pow, hs1, hs2]
    have hk2 : (τ : ℝ) * r ≤ 2 * k := by
      have : τ * r ≤ 2 * k := by omega
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ (r : ℝ) * t := by positivity
    have := mul_le_mul_of_nonneg_left hk2 h0
    push_cast
    nlinarith
  have hfinal := (mul_le_mul_of_nonneg_left hsq hc0.le).trans hbound
  push_cast at hfinal
  nlinarith

/-- **Theorem 3.** Assuming the degree bound for exact counting, for `n = 4t`, `n ≤ m ≤ n²/32`, `1 ≤ τ ≤ n/4` and
`τ m ≥ 8 n`, an algorithm that computes the minimum cut weight of all graphs on `n` vertices with at most `2m` edges
and weights between `1` and `τ` makes at least `c m √(τ/n)` adjacency array queries. -/
theorem minCut_allDensities (hc : CountDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t τ m : ℕ) [NeZero t] (T : ℕ) (S : Type) [Fintype S] [DecidableEq S]
      (q : QAlg (Vx t) T S), 4 * t ≤ m → 32 * m ≤ (4 * t) ^ 2 → 1 ≤ τ → 4 * τ ≤ 4 * t → 8 * (4 * t) ≤ τ * m →
      q.ComputesOn τ (2 * m) → c * ((m : ℝ) * (Real.sqrt τ / Real.sqrt (4 * t : ℕ))) ≤ T := by
  obtain ⟨c, hc0, hc1⟩ := hc
  refine ⟨c / 16, by positivity, ?_⟩
  intro t τ m _ T S _ _ q hm hm' hτ hτt hτm hq
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hsq : (4 * t) ^ 2 = 16 * (t * t) := by ring
  have ht8 : 8 ≤ t := by
    have : 8 * t ≤ t * t := by omega
    exact Nat.le_of_mul_le_mul_right this ht
  set r := max 1 (m / (8 * t)) with hrdef
  have hdiv := Nat.div_add_mod m (8 * t)
  have hmod := Nat.mod_lt m (show 0 < 8 * t by omega)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrq : m / (8 * t) ≤ r := le_max_right _ _
  have hmr : m ≤ 16 * (t * r) := by
    have h1 : 8 * t * (m / (8 * t)) ≤ 8 * t * r := Nat.mul_le_mul_left _ hrq
    have h2 : 8 * t * 1 ≤ 8 * t * r := Nat.mul_le_mul_left _ hr1
    have h3 : 16 * (t * r) = 8 * t * r + 8 * t * r := by ring
    omega
  have hrt : 2 * r < t := by
    have h1 : m / (8 * t) ≤ t / 16 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h2 : 8 * t * (m / (8 * t)) ≤ m := Nat.mul_div_le _ _
      have h3 : t * (m / (8 * t) * 16) ≤ t * t := by
        have : t * (m / (8 * t) * 16) = 2 * (8 * t * (m / (8 * t))) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h3 ht
    omega
  have hE : 4 * t * (2 * r) ≤ 2 * m := by
    have h1 : 4 * t * (2 * r) = 8 * t * r := by ring
    have h2 : 8 * t * (m / (8 * t)) ≤ m := Nat.mul_div_le _ _
    rcases le_total (m / (8 * t)) 1 with h | h
    · have : r = 1 := max_eq_left h
      rw [h1, this]
      omega
    · have : r = m / (8 * t) := max_eq_right h
      rw [h1, this]
      omega
  have hτr : 2 ≤ τ * r := by
    rcases Nat.lt_or_ge τ 2 with h | h
    · have h1 : τ = 1 := by omega
      rw [h1, one_mul] at hτm ⊢
      have : 4 ≤ m / (8 * t) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        omega
      omega
    · exact h.trans (Nat.le_mul_of_pos_right _ hr1)
  have hb := sparse_bound hc0 hc1 t τ r (2 * m) q hrt hτ (by omega) hτr hE hq
  have hs4 : Real.sqrt (4 * t : ℕ) = 2 * Real.sqrt t := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hst : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.2 (by exact_mod_cast ht)
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hmr' : (m : ℝ) ≤ 16 * ((t : ℝ) * r) := by exact_mod_cast hmr
  have hkey : (m : ℝ) * (Real.sqrt τ / Real.sqrt (4 * t : ℕ)) ≤ 8 * ((r : ℝ) * Real.sqrt t * Real.sqrt τ) := by
    rw [hs4, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : 8 * ((r : ℝ) * Real.sqrt t * Real.sqrt τ) * (2 * Real.sqrt t)
        = 16 * ((t : ℝ) * r) * Real.sqrt τ := by
      linear_combination (16 * (r : ℝ) * Real.sqrt τ) * hss
    rw [this]
    exact mul_le_mul_of_nonneg_right hmr' (Real.sqrt_nonneg _)
  calc c / 16 * ((m : ℝ) * (Real.sqrt τ / Real.sqrt (4 * t : ℕ)))
      ≤ c / 16 * (8 * ((r : ℝ) * Real.sqrt t * Real.sqrt τ)) := mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = c / 2 * ((r : ℝ) * Real.sqrt t * Real.sqrt τ) := by ring
    _ ≤ T := hb

/-- **Theorem 3, simple graphs.** Assuming the degree bound for exact counting and the connectivity bound of [2],
for `n = 4t` and `n ≤ m ≤ n²/32`, edge connectivity of simple graphs with at most `2m` edges needs
`Ω(max {n, m/√n})` adjacency array queries. -/
theorem minCut_simple (hc : CountDegree) (hconn : ConnectivityBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t m : ℕ) [NeZero t] (T : ℕ) (S : Type) [Fintype S] [DecidableEq S]
      (q : QAlg (Vx t) T S), 4 * t ≤ m → 32 * m ≤ (4 * t) ^ 2 → q.ComputesOn 1 (2 * m) →
      c * max ((4 * t : ℕ) : ℝ) ((m : ℝ) / Real.sqrt (4 * t : ℕ)) ≤ T + 1 := by
  obtain ⟨c₁, hc₁, h₁⟩ := minCut_allDensities hc
  obtain ⟨c₂, hc₂, h₂⟩ := hconn
  refine ⟨min c₁ (c₂ / 8), lt_min hc₁ (by positivity), ?_⟩
  intro t m _ T S _ _ q hm hm' hq
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hcard : Fintype.card (Vx t) = 4 * t := by
    rw [Fintype.card_prod, ZMod.card]
    rfl
  have hn : c₂ * ((4 * t : ℕ) : ℝ) ≤ T + 1 := by
    have := h₂ (Vx t) T S q (fun G a k hr he hrep hmin =>
      hq G a k hr (he.trans (by rw [hcard]; omega)) hrep hmin)
    rwa [hcard] at this
  have hn0 : (0 : ℝ) ≤ ((4 * t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmin0 : 0 ≤ min c₁ (c₂ / 8) := le_min hc₁.le (by positivity)
  have hsmall : min c₁ (c₂ / 8) * ((4 * t : ℕ) : ℝ) ≤ T + 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hn0) hn
    linarith
  rw [mul_max_of_nonneg _ _ hmin0]
  refine max_le hsmall ?_
  have hs : 0 < Real.sqrt (4 * t : ℕ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < 4 * t))
  rcases Nat.lt_or_ge m (8 * (4 * t)) with h | h
  · have hmn : (m : ℝ) / Real.sqrt (4 * t : ℕ) ≤ 8 * ((4 * t : ℕ) : ℝ) := by
      rw [div_le_iff₀ hs]
      have h1 : (m : ℝ) ≤ 8 * ((4 * t : ℕ) : ℝ) := by exact_mod_cast h.le
      have h2 : 1 ≤ Real.sqrt (4 * t : ℕ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast (by omega : 1 ≤ 4 * t)
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
    calc _ ≤ c₂ / 8 * (8 * ((4 * t : ℕ) : ℝ)) :=
          mul_le_mul (min_le_right _ _) hmn (by positivity) (by positivity)
      _ = c₂ * ((4 * t : ℕ) : ℝ) := by ring
      _ ≤ T + 1 := hn
  · have := h₁ t 1 m T S q hm hm' le_rfl (by omega) (by omega) hq
    rw [Nat.cast_one, Real.sqrt_one, mul_one_div] at this
    calc _ ≤ c₁ * ((m : ℝ) / Real.sqrt (4 * t : ℕ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ T := this
      _ ≤ T + 1 := by linarith

/-! ## Finding the cut -/

/-- The degree argument on the five class graph. -/
theorem shores_degree {c : ℝ} (hc0 : 0 < c) (hdeg : CountDegreeWith c) (t τ : ℕ) [NeZero t]
    (q : QAlg (Vx5 t) T S) (dec : ℕ → Finset (Vx5 t)) (ht : 9 ≤ t) (hτ : 1 ≤ τ) (hτt : τ ≤ t)
    (hq : q.ComputesShores τ dec) :
    c / 4 * ((t : ℝ) * Real.sqrt t * Real.sqrt τ) ≤ T := by
  classical
  set m := τ * (t - 1) with hm
  set k := m / 2 - 1 with hk
  have hm8 : 8 ≤ m := by
    have : 8 ≤ t - 1 := by omega
    calc 8 ≤ 1 * (t - 1) := by omega
      _ ≤ τ * (t - 1) := Nat.mul_le_mul_right _ hτ
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 * k + 2 ≤ τ * (t - 1) := by omega
  have hmt : m + 1 ≤ t * t := by
    have h1 : τ * (t - 1) ≤ t * (t - 1) := Nat.mul_le_mul_right _ hτt
    have h2 : t * (t - 1) + 1 ≤ t * t := by
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    omega
  have hk3 : 2 * k + 2 ≤ t * t := by omega
  obtain ⟨Ed, -, hE⟩ : ∃ Ed ⊆ (univ : Finset (ZMod t × ZMod t)), Ed.card = 2 * k :=
    exists_subset_card_eq (by
      rw [card_univ, Fintype.card_prod, ZMod.card]
      omega)
  have hcard : Fintype.card (Cell t) = t * t := by simp [ZMod.card]
  let L := flisting (t := t) τ hτ Ed
  let P : ℕ → Prop := fun n => dec n = Eshore t ∨ dec n = (Eshore t)ᶜ
  have hEne : (Eshore t).Nonempty ∧ (Eshore t)ᶜ.Nonempty :=
    ⟨⟨.inr 0, by simp [Eshore]⟩, ⟨.inl (.A, 0), by simp [Eshore]⟩⟩
  have hsh : ∀ x : Cell t → Bool, 2 / 3 ≤ q.prob (L.arr x) (fun n => (fgraph τ Ed x).IsShore (dec n)) :=
    fun x => hq (fgraph τ Ed x) (L.arr x) (fgraph_ratio τ hτ Ed x) (L.represents x)
  have hbound := L.degree_bound hdeg q P k hk1 (by rw [hcard]; omega)
    (by
      intro x hx
      have hx' : wtX x = k + 1 := hx
      refine (hsh x).trans (q.prob_mono _ _ _ ?_)
      intro n hn
      by_contra hP
      have h1 : dec n ≠ Eshore t := fun h => hP (Or.inl h)
      have h2 : dec n ≠ (Eshore t)ᶜ := fun h => hP (Or.inr h)
      have hgt := (fcut_ge τ k Ed x hE hk2 hk3 hx'.le (dec n) hn.1 hn.2.1 h1 h2).2 hx'
      have hle := hn.2.2 (Eshore t) hEne.1 hEne.2
      rw [(fcut_E τ Ed x).1, hE] at hle
      omega)
    (by
      intro x hx
      have hx' : wtX x + 1 = k := hx
      have h1 := hsh x
      have h3 := q.prob_add_le (L.arr x) P (fun n => (fgraph τ Ed x).IsShore (dec n)) (by
        intro n hn hs
        obtain ⟨Y, hY, hY', hcut⟩ := fcut_ACE τ Ed x
        have hle := hs.2.2 Y hY hY'
        rw [hcut] at hle
        have : (fgraph τ Ed x).cut (dec n) = 2 * k := by
          rcases hn with h | h
          · rw [h, (fcut_E τ Ed x).1, hE]
          · rw [h, (fcut_E τ Ed x).2, hE]
        omega)
      linarith)
  rw [hcard] at hbound
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hkτ : (τ : ℝ) * t ≤ 4 * k := by
    have hnat : τ * t ≤ 4 * k := by
      have h1 : 2 * k + 3 ≥ m := by omega
      obtain ⟨r, hr⟩ : ∃ r, t = r + 9 := ⟨t - 9, by omega⟩
      have hm' : m = τ * (r + 8) := by
        rw [hm, hr]
        congr 1
      rw [hr]
      subst hr
      nlinarith
    exact_mod_cast hnat
  have hsq : (t : ℝ) * Real.sqrt t * Real.sqrt τ / 2 ≤ Real.sqrt (((t * t : ℕ) : ℝ) * k) := by
    apply Real.le_sqrt_of_sq_le
    have hs1 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hs2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have : ((t : ℝ) * Real.sqrt t * Real.sqrt τ / 2) ^ 2
        = (t : ℝ) * t * ((Real.sqrt t * Real.sqrt t) * (Real.sqrt τ * Real.sqrt τ)) / 4 := by ring
    rw [this, hs1, hs2]
    push_cast
    have ht2 : (0 : ℝ) ≤ (t : ℝ) * t := by positivity
    nlinarith
  have hfinal : c * ((t : ℝ) * Real.sqrt t * Real.sqrt τ / 2) ≤ ((2 * T : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hsq hc0.le).trans hbound
  push_cast at hfinal
  nlinarith

/-- **Theorem 4.** Assuming the degree bound for exact counting, any quantum algorithm that outputs a shore of a
minimum cut in the adjacency array model on `n = 5t` vertices, for all graphs with weights between `1` and `τ`,
`1 ≤ τ ≤ n/4`, makes `Ω(n^{3/2} √τ)` queries. -/
theorem minCut_shores_bound (hc : CountDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t τ : ℕ) [NeZero t] (T : ℕ) (S : Type) [Fintype S] [DecidableEq S]
      (q : QAlg (Vx5 t) T S) (dec : ℕ → Finset (Vx5 t)), 1 ≤ τ → 4 * τ ≤ 5 * t → q.ComputesShores τ dec →
      c * (((5 * t : ℕ) : ℝ) * Real.sqrt (5 * t : ℕ) * Real.sqrt τ) ≤ T + 1 := by
  obtain ⟨c, hc0, hc1⟩ := hc
  refine ⟨min (c / 120) (1 / 1120), by positivity, ?_⟩
  intro t τ _ T S _ _ q dec hτ hτt hq
  have ht0 : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ ((5 * t : ℕ) : ℝ) * Real.sqrt (5 * t : ℕ) * Real.sqrt τ := by positivity
  by_cases ht : 9 ≤ t
  · set τ' := min τ t with hτ'
    have hq' : q.ComputesShores τ' dec := by
      intro G a hr hrep
      refine hq G a (fun u v => ?_) hrep
      rcases hr u v with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, h.2.trans (min_le_left _ _)⟩
    have hbound := shores_degree hc0 hc1 t τ' q dec ht (by omega) (min_le_right _ _) hq'
    have hsτ : Real.sqrt τ ≤ 2 * Real.sqrt τ' := by
      rw [show (2 : ℝ) * Real.sqrt τ' = Real.sqrt (4 * τ') by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      have : τ ≤ 4 * τ' := by omega
      exact_mod_cast this
    have hs5 : Real.sqrt (5 * t : ℕ) ≤ 3 * Real.sqrt t := by
      push_cast
      rw [Real.sqrt_mul (by norm_num)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hY : (0 : ℝ) ≤ (t : ℝ) * Real.sqrt t * Real.sqrt τ' := by positivity
    have hX30 : ((5 * t : ℕ) : ℝ) * Real.sqrt (5 * t : ℕ) * Real.sqrt τ
        ≤ 30 * ((t : ℝ) * Real.sqrt t * Real.sqrt τ') := by
      calc _ ≤ ((5 * t : ℕ) : ℝ) * (3 * Real.sqrt t) * (2 * Real.sqrt τ') :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs5 (Nat.cast_nonneg _)) hsτ (Real.sqrt_nonneg _)
              (by positivity)
        _ = 30 * ((t : ℝ) * Real.sqrt t * Real.sqrt τ') := by push_cast; ring
    calc _ ≤ c / 120 * (((5 * t : ℕ) : ℝ) * Real.sqrt (5 * t : ℕ) * Real.sqrt τ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hX
      _ ≤ c / 120 * (30 * ((t : ℝ) * Real.sqrt t * Real.sqrt τ')) :=
          mul_le_mul_of_nonneg_left hX30 (by positivity)
      _ = c / 4 * ((t : ℝ) * Real.sqrt t * Real.sqrt τ') := by ring
      _ ≤ T := hbound
      _ ≤ T + 1 := by linarith
  · have hs1 : Real.sqrt (5 * t : ℕ) ≤ 7 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : 5 * t ≤ 49 := by omega
      exact le_trans (b := ((49 : ℕ) : ℝ)) (by exact_mod_cast this) (by norm_num)
    have hs2 : Real.sqrt τ ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : τ ≤ 16 := by omega
      exact le_trans (b := ((16 : ℕ) : ℝ)) (by exact_mod_cast this) (by norm_num)
    have hn : ((5 * t : ℕ) : ℝ) ≤ 40 := by
      have : 5 * t ≤ 40 := by omega
      exact_mod_cast this
    have hprod : ((5 * t : ℕ) : ℝ) * Real.sqrt (5 * t : ℕ) * Real.sqrt τ ≤ 1120 := by
      calc _ ≤ (40 : ℝ) * 7 * 4 :=
            mul_le_mul (mul_le_mul hn hs1 (Real.sqrt_nonneg _) (by norm_num)) hs2 (Real.sqrt_nonneg _)
              (by norm_num)
        _ = 1120 := by norm_num
    calc _ ≤ (1 / 1120 : ℝ) * (((5 * t : ℕ) : ℝ) * Real.sqrt (5 * t : ℕ) * Real.sqrt τ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX
      _ ≤ (1 / 1120 : ℝ) * 1120 := by gcongr
      _ = 1 := by norm_num
      _ ≤ T + 1 := by linarith

end MinCutArray
