import VaryingLatencyNot.Slow

/-!
# A NOT network with `5 L² + L + 5` neurons besides the input

A chain of `5 L² + 1` neurons starts `L + 1` self-sustaining neurons `v 0, ..., v L`, at least `5 L` rounds apart. If the input is on,
the memory neuron `m` keeps the inhibitory neuron `r` active, which switches every `v i` off after fewer than `3 L` rounds, so the output `z` never sees
spikes of two of them in one round. If the input is off, all `v i` stay on, and `z` receives `L + 1` spikes in some round.
-/

noncomputable section

namespace VaryingLatencyNot

open Finset Classical

/-- The neurons of the network. -/
inductive N (L : ℕ) : Type
  | c (i : Fin (5 * L * L + 1))
  | v (i : Fin (L + 1))
  | x
  | m
  | r
  | z

namespace N

variable {L : ℕ}

/-- The neurons as a sum type. -/
def equiv (L : ℕ) : (Fin (5 * L * L + 1) ⊕ Fin (L + 1)) ⊕ Fin 4 ≃ N L where
  toFun
    | .inl (.inl i) => c i
    | .inl (.inr i) => v i
    | .inr 0 => x
    | .inr 1 => m
    | .inr 2 => r
    | .inr 3 => z
  invFun
    | c i => .inl (.inl i)
    | v i => .inl (.inr i)
    | x => .inr 0
    | m => .inr 1
    | r => .inr 2
    | z => .inr 3
  left_inv := by
    rintro ((i | i) | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  right_inv := by rintro (i | i | _ | _ | _ | _) <;> rfl

instance : Fintype (N L) := Fintype.ofEquiv _ (equiv L)

theorem card : Fintype.card (N L) = 5 * L * L + L + 6 := by
  rw [← Fintype.card_congr (equiv L)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_eq (f : N L → ℝ) :
    ∑ u, f u = ∑ i, f (c i) + ∑ i, f (v i) + (f x + f m + f r + f z) := by
  rw [← (equiv L).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_four]
  rfl

/-- The weights. -/
def W : N L → N L → ℝ
  | c i, c j => if j.1 = i.1 + 1 then 1 else 0
  | c i, v j => if i.1 = 5 * L * j.1 then 1 else 0
  | v i, v j => if i = j then 1 else 0
  | v _, z => 1
  | x, m => 1
  | m, m => 1
  | m, r => 1
  | r, v _ => -2
  | _, _ => 0

/-- The thresholds. -/
def B : N L → ℝ
  | z => L + 1
  | _ => 1

/-- Only the first neuron of the chain fires in round `0`. -/
def start : Finset (N L) := {c 0}

theorem signed : Signed (W (L := L)) := by
  intro u
  rcases u with i | i | _ | _ | _ | _
  case r => right; intro v; rcases v with j | j | _ | _ | _ | _ <;> simp [W]
  all_goals
    left; intro v
    rcases v with j | j | _ | _ | _ | _ <;> simp only [W] <;> (try split_ifs) <;> norm_num

end N

section

variable {V : Type*} [Fintype V] {w : V → V → ℝ} {l : V → V → ℕ → ℕ} {F : ℕ → V → Prop} {τ : ℕ} {u v : V}

theorem arr_of_zero (h : w u v = 0) : arr w l F τ u v = 0 := by simp [arr, h]

theorem one_le_arr (h : w u v = 1) {s : ℕ} (h1 : s ≤ τ) (h2 : s + lat l u v s = τ + 1) (h3 : F s u) :
    1 ≤ arr w l F τ u v := by
  have := le_arr (l := l) (F := F) (τ := τ) (show 0 ≤ w u v by rw [h]; norm_num) {s} (fun s' hs' => by
    rw [mem_singleton] at hs'; subst hs'; exact ⟨h1, h2, h3⟩)
  simpa [h] using this

theorem exists_of_arr (h : 0 < arr w l F τ u v) : ∃ s, s ≤ τ ∧ s + lat l u v s = τ + 1 ∧ F s u := by
  by_contra hne
  push_neg at hne
  exact absurd (arr_eq_zero (w := w) fun s h1 h2 => hne s h1 h2) h.ne'

end

section

open N

variable {L : ℕ} {X : ℕ → Prop} {l : N L → N L → ℕ → ℕ}

local notation "Fi" => Fires (W (L := L)) B start N.x X l
local notation "A" => arr (W (L := L)) l (Fires (W (L := L)) B start N.x X l)

theorem fires_c_zero (τ : ℕ) : Fi τ (c 0) ↔ τ = 0 := by
  cases τ with
  | zero => rw [fires_zero (by simp)]; simp [start]
  | succ τ =>
    rw [fires_succ (by simp), sum_eq]
    have h1 : ∀ i, A τ (c i) (c 0) = 0 := fun i => arr_of_zero (by simp [W])
    have h2 : ∀ i, A τ (v i) (c 0) = 0 := fun i => arr_of_zero (by simp [W])
    rw [sum_eq_zero fun i _ => h1 i, sum_eq_zero fun i _ => h2 i, arr_of_zero (by simp [W]), arr_of_zero (by simp [W]),
      arr_of_zero (by simp [W]), arr_of_zero (by simp [W])]
    simp [B]

theorem fires_c_succ (τ : ℕ) {i j : Fin (5 * L * L + 1)} (hij : j.1 = i.1 + 1) :
    Fi τ (c j) ↔ ∃ s, s + l (c i) (c j) s = τ ∧ 1 ≤ τ ∧ s < τ ∧ Fi s (c i) := by
  have hne : (c i : N L) ≠ c j := by
    intro h
    have : i = j := by injection h
    rw [this] at hij; omega
  cases τ with
  | zero =>
    rw [fires_zero (by simp)]
    constructor
    · intro h
      simp only [start, mem_singleton] at h
      have : j = 0 := by injection h
      rw [this] at hij; simp at hij
    · rintro ⟨_, _, h, _⟩; omega
  | succ τ =>
    rw [fires_succ (by simp), sum_eq]
    have h1 : ∀ k ∈ univ, k ≠ i → A τ (c k) (c j) = 0 := fun k _ hk => arr_of_zero (by
      simp only [W]; rw [if_neg]; intro h; exact hk (Fin.ext (by omega)))
    have h2 : ∀ k, A τ (v k) (c j) = 0 := fun i => arr_of_zero (by simp [W])
    have hw : W (c i : N L) (c j) = 1 := by simp [W, hij]
    rw [sum_eq_single i h1 (by simp), sum_eq_zero fun i _ => h2 i, arr_of_zero (u := N.x) (by simp [W]),
      arr_of_zero (u := N.m) (by simp [W]), arr_of_zero (u := N.r) (by simp [W]), arr_of_zero (u := N.z) (by simp [W])]
    simp only [B, add_zero]
    constructor
    · intro h
      obtain ⟨s, h3, h4, h5⟩ := exists_of_arr (lt_of_lt_of_le one_pos h)
      rw [lat, if_neg hne] at h4
      exact ⟨s, h4, by omega, by omega, h5⟩
    · rintro ⟨s, h3, _, h4, h5⟩
      exact one_le_arr hw (by omega) (by rw [lat, if_neg hne]; exact h3) h5

/-- Every neuron of the chain fires exactly once, and the firing times increase. -/
theorem chain_times (hl : ∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) :
    ∃ T : ℕ → ℕ, (∀ i j, i ≤ j → T i + (j - i) ≤ T j) ∧
      ∀ i : Fin (5 * L * L + 1), ∀ τ, Fi τ (c i) ↔ τ = T i.1 := by
  have h1 : ∀ n, ∃ t, ∀ i : Fin (5 * L * L + 1), i.1 = n → ∀ τ, Fi τ (c i) ↔ τ = t := by
    intro n
    induction n with
    | zero => exact ⟨0, fun i hi τ => by rw [show i = 0 from Fin.ext hi]; exact fires_c_zero τ⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      by_cases hn : n + 1 < 5 * L * L + 1
      · refine ⟨t + l (c ⟨n, by omega⟩) (c ⟨n + 1, hn⟩) t, fun i hi τ => ?_⟩
        rw [show i = ⟨n + 1, hn⟩ from Fin.ext hi, fires_c_succ τ (i := ⟨n, by omega⟩) rfl]
        have h2 := hl (c ⟨n, by omega⟩) (c ⟨n + 1, hn⟩) t
        constructor
        · rintro ⟨s, h3, _, _, h4⟩
          rw [ht _ rfl] at h4
          subst h4; exact h3.symm
        · intro h
          exact ⟨t, h.symm, by omega, by omega, (ht _ rfl t).2 rfl⟩
      · exact ⟨0, fun i hi => absurd i.2 (by omega)⟩
  choose T₀ hT₀ using h1
  -- beyond the end of the chain continue with steps of one
  let M := 5 * L * L
  refine ⟨fun n => if n ≤ M then T₀ n else T₀ M + (n - M), ?_, fun i τ => ?_⟩
  · have hstep : ∀ n, n + 1 ≤ M → T₀ n + 1 ≤ T₀ (n + 1) := by
      intro n hn
      have h3 := (hT₀ (n + 1) ⟨n + 1, by omega⟩ rfl (T₀ (n + 1))).2 rfl
      rw [fires_c_succ _ (i := ⟨n, by omega⟩) rfl] at h3
      obtain ⟨s, h4, _, h5, h6⟩ := h3
      rw [hT₀ n _ rfl] at h6
      omega
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      by_cases h : j + 1 ≤ M
      · have := hstep j h
        simp only [if_pos h, if_pos (show j ≤ M by omega)] at ih ⊢
        omega
      · by_cases h' : j ≤ M
        · have : j = M := by omega
          subst this
          simp only [if_pos (le_refl M), if_neg h] at ih ⊢
          omega
        · simp only [if_neg h, if_neg h'] at ih ⊢
          omega
  · simp only [if_pos (show i.1 ≤ M by have := i.2; omega)]
    exact hT₀ i.1 i rfl τ

theorem fires_v_succ (τ : ℕ) (j : Fin (L + 1)) (hj : 5 * L * j.1 < 5 * L * L + 1) :
    Fi (τ + 1) (v j) ↔ 1 ≤ A τ (c ⟨5 * L * j.1, hj⟩) (v j) + A τ (v j) (v j) + A τ r (v j) := by
  rw [fires_succ (by simp), sum_eq]
  have h1 : ∀ k ∈ univ, k ≠ (⟨5 * L * j.1, hj⟩ : Fin (5 * L * L + 1)) → A τ (c k) (v j) = 0 := fun k _ hk =>
    arr_of_zero (by simp only [W]; rw [if_neg]; intro h; exact hk (Fin.ext h))
  have h2 : ∀ k ∈ univ, k ≠ j → A τ (v k) (v j) = 0 := fun k _ hk => arr_of_zero (by simp only [W]; rw [if_neg hk])
  rw [sum_eq_single _ h1 (by simp), sum_eq_single _ h2 (by simp), arr_of_zero (u := N.x) (by simp [W]),
    arr_of_zero (u := N.m) (by simp [W]), arr_of_zero (u := N.z) (by simp [W])]
  simp only [B, zero_add, add_zero]

theorem fires_m_succ (τ : ℕ) : Fi (τ + 1) m ↔ 1 ≤ A τ x m + A τ m m := by
  rw [fires_succ (by simp), sum_eq, sum_eq_zero fun i _ => arr_of_zero (by simp [W]),
    sum_eq_zero fun i _ => arr_of_zero (by simp [W]), arr_of_zero (u := N.r) (by simp [W]), arr_of_zero (u := N.z) (by simp [W])]
  simp only [B, zero_add, add_zero]

theorem fires_r_succ (τ : ℕ) : Fi (τ + 1) r ↔ 1 ≤ A τ m r := by
  rw [fires_succ (by simp), sum_eq, sum_eq_zero fun i _ => arr_of_zero (by simp [W]),
    sum_eq_zero fun i _ => arr_of_zero (by simp [W]), arr_of_zero (u := N.r) (by simp [W]), arr_of_zero (u := N.z) (by simp [W]),
    arr_of_zero (u := N.x) (by simp [W])]
  simp only [B, zero_add, add_zero]

theorem fires_z_succ (τ : ℕ) : Fi (τ + 1) z ↔ (L : ℝ) + 1 ≤ ∑ j, A τ (v j) z := by
  rw [fires_succ (by simp), sum_eq, sum_eq_zero fun i _ => arr_of_zero (by simp [W]),
    arr_of_zero (u := N.r) (by simp [W]), arr_of_zero (u := N.z) (by simp [W]),
    arr_of_zero (u := N.x) (by simp [W]), arr_of_zero (u := N.m) (by simp [W])]
  simp only [B, zero_add, add_zero]

theorem idx_lt (j : Fin (L + 1)) : 5 * L * j.1 < 5 * L * L + 1 :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 j.2))

/-- With the input off, `m` and `r` are silent. -/
theorem off_silent (hX : ∀ τ, ¬ X τ) : (∀ τ, ¬ Fi τ m) ∧ ∀ τ, ¬ Fi τ r := by
  have hm : ∀ τ, ¬ Fi τ m := by
    intro τ
    induction τ with
    | zero => rw [fires_zero (by simp)]; simp [start]
    | succ τ ih =>
      rw [fires_m_succ, arr_eq_zero (u := N.x) fun s _ _ h => hX s ((fires_input s).1 h),
        arr_eq_zero (u := N.m) fun s _ h2 h => ih ?_]
      · norm_num
      · rw [lat, if_pos rfl] at h2
        have : s = τ := by omega
        exact this ▸ h
  refine ⟨hm, fun τ => ?_⟩
  cases τ with
  | zero => rw [fires_zero (by simp)]; simp [start]
  | succ τ => rw [fires_r_succ, arr_eq_zero fun s _ _ h => hm s h]; norm_num

/-- With the input on in round `0`, inhibition reaches every `v j` in every stretch of `3 L - 1` rounds. -/
theorem on_inhibits (hl : ∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) (hX : X 0) (j : Fin (L + 1)) {p : ℕ} (hp : 1 ≤ p) :
    ∃ τ, p ≤ τ ∧ τ + 1 < p + 3 * L ∧ A τ r (v j) ≤ -2 := by
  have hx := hl N.x N.m 0
  have hm : ∀ τ, l N.x N.m 0 ≤ τ → Fi τ m := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      obtain ⟨a, ha⟩ : ∃ a, l (N.x : N L) N.m 0 = a + 1 := ⟨l N.x N.m 0 - 1, by omega⟩
      rw [ha, fires_m_succ]
      have h1 : 1 ≤ A a x m := one_le_arr (by simp [W]) (Nat.zero_le _) (by rw [lat, if_neg (by simp)]; omega)
        ((fires_input 0).2 hX)
      have h2 : 0 ≤ A a m m := arr_nonneg (by simp [W])
      linarith
    | succ τ hτ ih =>
      rw [fires_m_succ]
      have h1 : 1 ≤ A τ m m := one_le_arr (by simp [W]) (le_refl τ) (by rw [lat, if_pos rfl]) ih
      have h2 : 0 ≤ A τ x m := arr_nonneg (by simp [W])
      linarith
  set s := max p L with hs
  have hs1 : p ≤ s := le_max_left _ _
  have hs2 : L ≤ s := le_max_right _ _
  have hs3 : s + 1 ≤ p + L := by omega
  have h1 := hl N.m N.r s
  obtain ⟨a, ha⟩ : ∃ a, s + l (N.m : N L) N.r s = a + 1 := ⟨s + l N.m N.r s - 1, by omega⟩
  have hr : Fi (a + 1) r := by
    rw [fires_r_succ]
    exact one_le_arr (by simp [W]) (by omega) (by rw [lat, if_neg (by simp)]; exact ha) (hm s (by omega))
  have h2 := hl N.r (v j) (a + 1)
  refine ⟨a + l N.r (v j) (a + 1), by omega, by omega, ?_⟩
  set τ := a + l (N.r : N L) (v j) (a + 1) with hτ
  have h3 : A τ r (v j) ≤ ∑ s ∈ ({a + 1} : Finset ℕ),
      (if s + lat l N.r (v j) s = τ + 1 ∧ Fi s r then W (N.r : N L) (v j) else 0) := by
    have hsub : ({a + 1} : Finset ℕ) ⊆ range (τ + 1) := by
      intro s hs
      rw [mem_singleton] at hs
      rw [mem_range]; omega
    rw [arr, ← sum_sdiff hsub]
    have : ∑ s ∈ range (τ + 1) \ {a + 1},
        (if s + lat l N.r (v j) s = τ + 1 ∧ Fi s r then W (N.r : N L) (v j) else 0) ≤ 0 :=
      sum_nonpos fun s _ => by split_ifs <;> simp [W]
    linarith
  rw [sum_singleton, if_pos ⟨by rw [lat, if_neg (by simp)]; omega, hr⟩] at h3
  simpa [W] using h3

/-- With the input off, `z` fires in some round. -/
theorem fires_off (hL : 1 ≤ L) (hl : ∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) (hX : ∀ τ, ¬ X τ) : ∃ τ, Fi τ z := by
  obtain ⟨T, _, hT⟩ := chain_times hl
  obtain ⟨_, hr⟩ := off_silent (L := L) (X := X) (l := l) hX
  have hrz : ∀ τ j, A τ r (v j) = 0 := fun τ j => arr_eq_zero fun s _ _ h => hr s h
  let P : Fin (L + 1) → ℕ := fun j => T (5 * L * j.1) + l (c ⟨5 * L * j.1, idx_lt j⟩) (v j) (T (5 * L * j.1))
  have hv : ∀ j, ∀ τ, P j ≤ τ → Fi τ (v j) := by
    intro j τ hτ
    have h1 := hl (c ⟨5 * L * j.1, idx_lt j⟩) (v j) (T (5 * L * j.1))
    induction τ, hτ using Nat.le_induction with
    | base =>
      obtain ⟨a, ha⟩ : ∃ a, P j = a + 1 := ⟨P j - 1, by simp only [P]; omega⟩
      rw [ha, fires_v_succ a j (idx_lt j), hrz]
      have h2 : 1 ≤ A a (c ⟨5 * L * j.1, idx_lt j⟩) (v j) :=
        one_le_arr (by simp [W]) (s := T (5 * L * j.1)) (by simp only [P] at ha; omega)
          (by rw [lat, if_neg (by simp)]; exact ha) ((hT _ _).2 rfl)
      have h3 : 0 ≤ A a (v j) (v j) := arr_nonneg (by simp [W])
      linarith
    | succ τ hτ ih =>
      rw [fires_v_succ τ j (idx_lt j), hrz]
      have h2 : 1 ≤ A τ (v j) (v j) := one_le_arr (by simp [W]) (le_refl τ) (by rw [lat, if_pos rfl]) ih
      have h3 : 0 ≤ A τ (c ⟨5 * L * j.1, idx_lt j⟩) (v j) := arr_nonneg (by simp [W])
      linarith
  by_contra hne
  push_neg at hne
  set Q := univ.sup P with hQ
  have hPQ : ∀ j, P j ≤ Q := fun j => le_sup (mem_univ j)
  set I := Ico Q (Q + L * L) with hI
  set J := Ico Q (Q + L * L + L - 1) with hJ
  -- the spikes of `v j` sent in the rounds of `I`
  have hcount : ∀ j, ((L * L : ℕ) : ℝ) ≤ ∑ τ ∈ J, A τ (v j) z := by
    intro j
    have hmap : ∀ s ∈ I, s + l (v j) N.z s - 1 ∈ J := by
      intro s hs
      have := hl (v j) N.z s
      rw [hI, mem_Ico] at hs
      rw [hJ, mem_Ico]; omega
    have h1 := card_eq_sum_card_fiberwise hmap
    have h2 : I.card = L * L := by rw [hI, Nat.card_Ico]; omega
    rw [← h2, h1, Nat.cast_sum]
    refine sum_le_sum fun τ _ => ?_
    have h3 := le_arr (w := W (L := L)) (l := l) (F := Fi) (τ := τ) (u := v j) (v := N.z) (by simp [W])
      (I.filter fun s => s + l (v j) N.z s - 1 = τ) (fun s hs => by
        obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
        have h4 := hl (v j) N.z s
        rw [hI, mem_Ico] at hs1
        refine ⟨by omega, by rw [lat, if_neg (by simp)]; omega, hv j s ((hPQ j).trans hs1.1)⟩)
    simpa [W] using h3
  have hsmall : ∀ τ ∈ J, ∑ j, A τ (v j) z ≤ L := by
    intro τ _
    have h1 := hne (τ + 1)
    rw [fires_z_succ, not_le] at h1
    -- the weight is a whole number
    have h2 : ∀ j, ∃ n : ℕ, A τ (v j) z = n := by
      intro j
      refine ⟨((range (τ + 1)).filter fun s => s + lat l (v j) N.z s = τ + 1 ∧ Fi s (v j)).card, ?_⟩
      rw [arr, ← sum_filter, sum_const, nsmul_eq_mul]
      simp [W]
    choose n hn using h2
    simp only [hn] at h1 ⊢
    have h3 : ∑ j, n j < L + 1 := by exact_mod_cast h1
    have h4 : ∑ j, n j ≤ L := by omega
    exact_mod_cast h4
  have h1 : ∑ j : Fin (L + 1), ((L * L : ℕ) : ℝ) ≤ ∑ j : Fin (L + 1), ∑ τ ∈ J, A τ (v j) z :=
    sum_le_sum fun j _ => hcount j
  rw [sum_comm] at h1
  have h2 := h1.trans (sum_le_sum hsmall)
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hJ, Nat.card_Ico] at h2
  have h3 : (L + 1) * (L * L) ≤ (Q + L * L + L - 1 - Q) * L := by exact_mod_cast h2
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have h4 : Q + (k + 1) * (k + 1) + (k + 1) - 1 - Q = (k + 1) * (k + 1) + k := by omega
  rw [h4] at h3
  nlinarith

theorem network_computes_not (hL : 1 ≤ L) (X₁ : ℕ → Prop) (hX₁ : X₁ 0) :
    ComputesNot (W (L := L)) B start N.x N.z X₁ L := by
  intro l hl
  constructor
  · exact fires_off hL hl fun _ h => h
  · -- input on
    intro τ
    obtain ⟨T, hTm, hT⟩ := chain_times (X := X₁) hl
    let P : Fin (L + 1) → ℕ := fun j => T (5 * L * j.1) + l (c ⟨5 * L * j.1, idx_lt j⟩) (v j) (T (5 * L * j.1))
    have hP1 : ∀ j, T (5 * L * j.1) + 1 ≤ P j ∧ P j ≤ T (5 * L * j.1) + L := fun j => by
      have := hl (c ⟨5 * L * j.1, idx_lt j⟩) (v j) (T (5 * L * j.1))
      simp only [P]; omega
    -- while `v j` fires, no inhibition has arrived
    have hv : ∀ j τ, Fires (W (L := L)) B start N.x X₁ l τ (v j) → P j ≤ τ ∧
        ∀ σ, P j ≤ σ → σ + 1 ≤ τ → -2 < arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) σ r (v j) := by
      intro j τ
      induction τ with
      | zero => rw [fires_zero (by simp)]; simp [start]
      | succ τ ih =>
        intro hf
        rw [fires_v_succ τ j (idx_lt j)] at hf
        have h1 : arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (c ⟨5 * L * j.1, idx_lt j⟩) (v j) ≤ 1 := by
          have := arr_le (w := W (L := L)) (l := l) (F := Fires (W (L := L)) B start N.x X₁ l) (τ := τ)
            (u := c ⟨5 * L * j.1, idx_lt j⟩) (v := v j) (by simp [W]) {T (5 * L * j.1)}
            (fun s _ _ h => by rw [mem_singleton]; exact (hT _ _).1 h)
          simpa [W] using this
        have h2 : arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (v j) (v j) ≤ 1 := by
          have := arr_le (w := W (L := L)) (l := l) (F := Fires (W (L := L)) B start N.x X₁ l) (τ := τ)
            (u := v j) (v := v j) (by simp [W]) {τ}
            (fun s _ h h' => by rw [lat, if_pos rfl] at h; rw [mem_singleton]; omega)
          simpa [W] using this
        have h3 : arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ r (v j) ≤ 0 := arr_nonpos (by simp [W])
        have h4 : -2 < arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ r (v j) := by linarith
        by_cases hprev : Fires (W (L := L)) B start N.x X₁ l τ (v j)
        · obtain ⟨h5, h6⟩ := ih hprev
          refine ⟨by omega, fun σ h7 h8 => ?_⟩
          by_cases h9 : σ = τ
          · rw [h9]; exact h4
          · exact h6 σ h7 (by omega)
        · have h5 : arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (v j) (v j) = 0 :=
            arr_eq_zero fun s _ h h' => hprev (by
              rw [lat, if_pos rfl] at h
              have : s = τ := by omega
              exact this ▸ h')
          obtain ⟨s, h6, h7, h8⟩ := exists_of_arr (lt_of_lt_of_le one_pos (by linarith :
            1 ≤ arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (c ⟨5 * L * j.1, idx_lt j⟩) (v j)))
          rw [lat, if_neg (by simp)] at h7
          have h9 : s = T (5 * L * j.1) := (hT _ _).1 h8
          subst h9
          have h10 : P j = τ + 1 := h7
          exact ⟨h10.le, fun σ h11 h12 => by omega⟩
    have hv2 : ∀ j τ, Fires (W (L := L)) B start N.x X₁ l τ (v j) → P j ≤ τ ∧ τ < P j + 3 * L := by
      intro j τ hf
      obtain ⟨h1, h2⟩ := hv j τ hf
      refine ⟨h1, ?_⟩
      obtain ⟨σ, h3, h4, h5⟩ := on_inhibits hl hX₁ j (p := P j) (by have := hP1 j; omega)
      by_contra hlt
      exact absurd h5 (not_le.2 (h2 σ h3 (by omega)))
    cases τ with
    | zero => rw [fires_zero (by simp)]; simp [start]
    | succ τ =>
      rw [fires_z_succ, not_le]
      have hbound : ∀ j, arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (v j) z ≤ L := by
        intro j
        have := arr_le (w := W (L := L)) (l := l) (F := Fires (W (L := L)) B start N.x X₁ l) (τ := τ)
          (u := v j) (v := N.z) (by simp [W]) (Ico (τ + 1 - L) (τ + 1)) (fun s h1 h2 _ => by
            rw [lat, if_neg (by simp)] at h2
            have := hl (v j) N.z s
            rw [mem_Ico]; omega)
        refine this.trans ?_
        rw [Nat.card_Ico]
        have h1 : τ + 1 - (τ + 1 - L) ≤ L := by omega
        have h2 : ((τ + 1 - (τ + 1 - L) : ℕ) : ℝ) ≤ L := by exact_mod_cast h1
        simpa [W] using h2
      have htime : ∀ j, arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (v j) z ≠ 0 →
          P j ≤ τ ∧ τ + 1 < P j + 4 * L := by
        intro j hj
        have h0 : 0 ≤ arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (v j) z := arr_nonneg (by simp [W])
        obtain ⟨s, h1, h2, h3⟩ := exists_of_arr (lt_of_le_of_ne h0 hj.symm)
        rw [lat, if_neg (by simp)] at h2
        have h4 := hl (v j) N.z s
        have h5 := hv2 j s h3
        omega
      have hsep : ∀ j k : Fin (L + 1), j.1 < k.1 → P j + 4 * L < P k := by
        intro j k hjk
        have h1 := hTm (5 * L * j.1) (5 * L * k.1) (Nat.mul_le_mul_left _ hjk.le)
        have h2 : 5 * L * j.1 + 5 * L ≤ 5 * L * k.1 := by
          calc 5 * L * j.1 + 5 * L = 5 * L * (j.1 + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hjk
        have h3 := hP1 j
        have h4 := hP1 k
        omega
      have hsum : ∑ j, arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (v j) z ≤ L := by
        by_cases hall : ∀ j, arr (W (L := L)) l (Fires (W (L := L)) B start N.x X₁ l) τ (v j) z = 0
        · rw [sum_eq_zero fun j _ => hall j]; exact Nat.cast_nonneg _
        · push_neg at hall
          obtain ⟨j, hj⟩ := hall
          rw [sum_eq_single j (fun k _ hk => ?_) (by simp)]
          · exact hbound j
          · by_contra hk0
            have h1 := htime j hj
            have h2 := htime k hk0
            rcases Nat.lt_or_ge j.1 k.1 with h | h
            · have := hsep j k h; omega
            · have := hsep k j (lt_of_le_of_ne h fun h' => hk (Fin.ext h')); omega
      linarith

end

end VaryingLatencyNot
