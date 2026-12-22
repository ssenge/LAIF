import Stock.Defs

/-!
# Lemma 2: the fee value is attained by the legs of the zigzag

* `feeVal`: `∑ (x_j - x_i - λ)` over a list of transactions.
* `dpState`: the fee programme after day `d`; `dp_sound`: no valid list beats its `cash`.
* `zState`, `zig_list`: the zigzag after day `d` and a valid list of its legs, counting an open leg.
* `lemma2`: with `m` the number of legs, `Z(λ) + λ m = f(m)` and `m` maximizes `f(k) - kλ`.
-/

namespace Stock

variable (x : ℕ → ℤ)

/-- Value of a list of transactions with fee `lam` each. -/
def feeVal (lam : ℚ) (L : List (ℕ × ℕ)) : ℚ := (profit x L : ℚ) - lam * L.length

/-- The fee programme `(cash, hold)` after day `d`. -/
def dpState (lam : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, -(x 0 : ℚ))
  | d + 1 => dpStep lam (dpState lam d) (x (d + 1))

/-- The zigzag after day `d`. -/
def zState (lam : ℚ) : ℕ → Z
  | 0 => ⟨0, x 0, x 0, false, 0⟩
  | d + 1 => zStep lam (zState lam d) (x (d + 1))

variable {x}

lemma profit_snoc (L : List (ℕ × ℕ)) (a : ℕ × ℕ) :
    profit x (L ++ [a]) = profit x L + (x a.2 - x a.1) := by simp [profit]

lemma feeVal_snoc (lam : ℚ) (L : List (ℕ × ℕ)) (a : ℕ × ℕ) :
    feeVal x lam (L ++ [a]) = feeVal x lam L + ((x a.2 : ℚ) - x a.1 - lam) := by
  simp only [feeVal, profit_snoc, List.length_append, List.length_singleton]; push_cast; ring

lemma days_snoc (L : List (ℕ × ℕ)) (a : ℕ × ℕ) : days (L ++ [a]) = days L ++ [a.1, a.2] := by
  simp [days]

lemma valid_nil_one {L : List (ℕ × ℕ)} (h : ∀ e ∈ days L, e < 1) (hp : (days L).Pairwise (· < ·)) :
    L = [] := by
  cases L with
  | nil => rfl
  | cons a L =>
    rw [days_cons] at h hp
    have := h a.1 (by simp); have h2 := h a.2 (by simp)
    have := (List.pairwise_cons.1 hp).1 a.2 (by simp)
    omega

lemma days_empty {L : List (ℕ × ℕ)} (h : ∀ e ∈ days L, False) : L = [] := by
  cases L with
  | nil => rfl
  | cons a L => rw [days_cons] at h; exact (h a.1 (by simp)).elim

lemma concat_split {n : ℕ} {L : List (ℕ × ℕ)} (hv : Valid n L) (hne : L ≠ []) :
    ∃ L' a, L = L' ++ [a] ∧ Valid n L' ∧ a.1 < a.2 ∧ a.2 < n ∧ ∀ e ∈ days L', e < a.1 := by
  obtain ⟨L', a, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
  simp only [List.concat_eq_append] at *
  have hp := hv.1; rw [days_snoc] at hp
  have hp' := List.pairwise_append.1 hp
  refine ⟨L', a, rfl, ⟨hp'.1, fun d hd => hv.2 d (by rw [days_snoc]; simp [hd])⟩, ?_, ?_, ?_⟩
  · simpa using (List.pairwise_cons.1 hp'.2.1).1 a.2 (by simp)
  · exact hv.2 _ (by rw [days_snoc]; simp)
  · intro e he; exact hp'.2.2 e he a.1 (by simp)

/-- Soundness of the fee programme. -/
theorem dp_sound (lam : ℚ) : ∀ d : ℕ,
    (∀ L, Valid (d + 1) L → feeVal x lam L ≤ (dpState x lam d).1) ∧
    (∀ L u, Valid (d + 1) L → (∀ e ∈ days L, e < u) → u ≤ d →
      feeVal x lam L - x u ≤ (dpState x lam d).2) := by
  intro d
  induction d with
  | zero =>
    refine ⟨fun L hL => ?_, fun L u hL hu hud => ?_⟩
    · have := valid_nil_one hL.2 hL.1
      subst this; simp [feeVal, dpState, profit]
    · have h0 : u = 0 := by omega
      subst h0
      have := days_empty (fun e he => by have := hu e he; omega)
      subst this; simp [feeVal, dpState, profit]
  | succ d ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hc : (dpState x lam d).1 ≤ (dpState x lam (d + 1)).1 := by simp [dpState, dpStep]
    have hh : (dpState x lam d).2 ≤ (dpState x lam (d + 1)).2 := by simp [dpState, dpStep]
    refine ⟨fun L hL => ?_, fun L u hL hu hud => ?_⟩
    · by_cases hne : L = []
      · subst hne
        have := ih1 [] ⟨by simp [days], by simp [days]⟩
        simp [feeVal, profit] at this ⊢; linarith
      obtain ⟨L', a, rfl, hv', hlt, hn, hall⟩ := concat_split hL hne
      by_cases hj : a.2 ≤ d
      · have hv'' : Valid (d + 1) (L' ++ [a]) :=
          ⟨hL.1, fun e he => by
            rw [days_snoc] at he
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with he | rfl | rfl
            · have := hall e he; omega
            · omega
            · omega⟩
        linarith [ih1 _ hv'']
      · have hj' : a.2 = d + 1 := by omega
        have hv2 : Valid (d + 1) L' := ⟨hv'.1, fun e he => by have := hall e he; omega⟩
        have := ih2 L' a.1 hv2 hall (by omega)
        rw [feeVal_snoc]
        have e1 : dpState x lam (d + 1) = dpStep lam (dpState x lam d) (x (d + 1)) := rfl
        have : (dpState x lam d).2 + (x (d + 1) : ℚ) - lam ≤ (dpState x lam (d + 1)).1 := by
          rw [e1]; simp [dpStep]
        rw [hj']; linarith
    · by_cases hu' : u ≤ d
      · have hv2 : Valid (d + 1) L := ⟨hL.1, fun e he => by have := hu e he; omega⟩
        linarith [ih2 L u hv2 hu hu']
      · have hu2 : u = d + 1 := by omega
        have hv2 : Valid (d + 1) L := ⟨hL.1, fun e he => by have := hu e he; omega⟩
        have h1 := ih1 L hv2
        have e1 : dpState x lam (d + 1) = dpStep lam (dpState x lam d) (x (d + 1)) := rfl
        have : (dpState x lam d).1 - (x (d + 1) : ℚ) ≤ (dpState x lam (d + 1)).2 := by
          rw [e1]; simp [dpStep]
        rw [hu2]; linarith

/-- Invariant of the zigzag with positions. -/
def ZInv (x : ℕ → ℤ) (lam : ℚ) (d : ℕ) (s : Z) : Prop :=
  ∃ L : List (ℕ × ℕ), Valid (d + 1) L ∧ L.length = s.legs ∧ s.C = feeVal x lam L ∧
    ∃ u ≤ d, (x u : ℚ) = s.lo ∧ (∀ e ∈ days L, e < u) ∧
      (s.up = true → ∃ v, u < v ∧ v ≤ d ∧ (x v : ℚ) = s.hi)

theorem zInv (lam : ℚ) : ∀ d, ZInv x lam d (zState x lam d) := by
  intro d
  induction d with
  | zero =>
    refine ⟨[], ⟨by simp [days], by simp [days]⟩, rfl, by simp [zState, feeVal, profit], 0, le_rfl,
      by simp [zState], by simp [days], by simp [zState]⟩
  | succ d ih =>
    obtain ⟨L, hv, hlen, hC, u, hud, hxu, hu, hup⟩ := ih
    set s := zState x lam d with hs
    have hvalid : ∀ L', Valid (d + 1) L' → Valid (d + 2) L' := fun L' h => ⟨h.1, fun e he => by
      have := h.2 e he; omega⟩
    have e1 : zState x lam (d + 1) = zStep lam s (x (d + 1)) := rfl
    rw [ZInv, e1]
    unfold zStep
    split_ifs with hup' hq hq
    · -- up, completes a leg
      obtain ⟨v, huv, hvd, hxv⟩ := hup hup'
      have hvL : Valid (d + 2) (L ++ [(u, v)]) := by
        refine ⟨?_, fun e he => ?_⟩
        · rw [days_snoc]
          refine List.pairwise_append.2 ⟨hv.1, by simp [huv], fun a ha b hb => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hu a ha
          · exact (hu a ha).trans huv
        · rw [days_snoc] at he
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | rfl | rfl
          · have := hv.2 e he; omega
          · omega
          · omega
      refine ⟨L ++ [(u, v)], hvL, by simp [hlen], ?_, d + 1, le_rfl, by simp, ?_, by simp⟩
      · rw [feeVal_snoc, ← hC]; simp only; rw [← hxu, ← hxv]
      · intro e he; rw [days_snoc] at he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl
        · have := hv.2 e he; omega
        · omega
        · omega
    · -- up, continues
      refine ⟨L, hvalid L hv, hlen, hC, ?_⟩
      by_cases hq' : s.hi ≤ x (d + 1)
      · refine ⟨u, by omega, hxu, hu, fun _ => ⟨d + 1, by omega, le_rfl, ?_⟩⟩
        simp only; rw [max_eq_right (by exact_mod_cast hq')]
      · refine ⟨u, by omega, hxu, hu, fun _ => ?_⟩
        obtain ⟨v, huv, hvd, hxv⟩ := hup hup'
        exact ⟨v, huv, by omega, by simp only; rw [max_eq_left (by push_cast at hq'; linarith [not_le.1 hq'])]; exact hxv⟩
    · -- down, starts a leg
      refine ⟨L, hvalid L hv, hlen, hC, u, by omega, hxu, hu, fun _ => ⟨d + 1, ?_, le_rfl, rfl⟩⟩
      omega
    · refine ⟨L, hvalid L hv, hlen, hC, ?_⟩
      by_cases hq' : (x (d + 1) : ℚ) ≤ s.lo
      · refine ⟨d + 1, le_rfl, by simp only; rw [min_eq_right hq'], fun e he => ?_, fun h => ?_⟩
        · have := hv.2 e he; omega
        · simp_all
      · refine ⟨u, by omega, by simp only; rw [min_eq_left (not_le.1 hq').le]; exact hxu, hu, fun h => ?_⟩
        simp_all


theorem inv_state (lam : ℚ) (hl : 0 ≤ lam) : ∀ d, Inv lam (zState x lam d) (dpState x lam d) := by
  intro d
  induction d with
  | zero => exact ⟨by simp [zVal, zState, dpState], by simp [zState, dpState]⟩
  | succ d ih => exact inv_step lam hl _ _ _ ih

/-- Number of legs of the zigzag after day `d`, an open leg included. -/
def zLegs (s : Z) : ℕ := s.legs + if s.up then 1 else 0

/-- **Lemma 2.** For a fee `lam ≥ 0` and prices on days `0, …, d`, let `Z` be the value of the zigzag and
`m` its number of legs (an open leg included). Then `F(lam) = max_k (f(k) - k lam) = Z`, attained at `k = m`,
and the legs have total profit `Z + lam m = f(m)`. -/
theorem lemma2 (lam : ℚ) (hl : 0 ≤ lam) (d : ℕ) :
    let s := zState x lam d
    (∀ k, ((fval x (d + 1) k : ℤ) : ℚ) - k * lam ≤ zVal lam s) ∧
    ((fval x (d + 1) (zLegs s) : ℤ) : ℚ) - (zLegs s : ℕ) * lam = zVal lam s ∧
    ((fval x (d + 1) (zLegs s) : ℤ) : ℚ) = zVal lam s + lam * (zLegs s : ℕ) := by
  intro s
  have hZ : (dpState x lam d).1 = zVal lam s := (inv_state lam hl d).1
  have hsound := (dp_sound (x := x) lam d).1
  have hup : ∀ k L, Valid (d + 1) L → L.length ≤ k → (profit x L : ℚ) ≤ zVal lam s + lam * k := by
    intro k L hL hk
    have := hsound L hL
    have hk' : (L.length : ℚ) ≤ k := by exact_mod_cast hk
    simp only [feeVal] at this
    nlinarith
  have hbdd : ∀ k, BddAbove {v | Attains x (d + 1) k v} := by
    intro k
    refine ⟨⌊zVal lam s + lam * k⌋, ?_⟩
    rintro v ⟨L, hL, hk, rfl⟩
    exact Int.le_floor.2 (hup k L hL hk)
  have h1 : ∀ k, ((fval x (d + 1) k : ℤ) : ℚ) ≤ zVal lam s + lam * k := by
    intro k
    have : fval x (d + 1) k ≤ ⌊zVal lam s + lam * k⌋ := by
      refine csSup_le ⟨0, [], ⟨by simp [days], by simp [days]⟩, by simp, by simp [profit]⟩ ?_
      rintro v ⟨L, hL, hk, rfl⟩
      exact Int.le_floor.2 (hup k L hL hk)
    exact (Int.cast_le.2 this).trans (Int.floor_le _)
  obtain ⟨Lf, hLf, hlen, hC, u, hud, hxu, hu, hupv⟩ := zInv (x := x) lam d
  -- the list of the legs, an open leg included
  have hfin : ∃ L, Valid (d + 1) L ∧ L.length = zLegs s ∧ feeVal x lam L = zVal lam s := by
    by_cases hup' : s.up = true
    · obtain ⟨v, huv, hvd, hxv⟩ := hupv hup'
      refine ⟨Lf ++ [(u, v)], ⟨?_, fun e he => ?_⟩, ?_, ?_⟩
      · rw [days_snoc]
        refine List.pairwise_append.2 ⟨hLf.1, by simp [huv], fun a ha b hb => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hu a ha
        · exact (hu a ha).trans huv
      · rw [days_snoc] at he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl
        · exact hLf.2 e he
        · omega
        · omega
      · simp [zLegs, hup', hlen, s]
      · rw [feeVal_snoc, ← hC]; simp only [zVal, hup', s] at *; rw [← hxu, ← hxv]; simp
    · have : s.up = false := by simpa using hup'
      refine ⟨Lf, hLf, by simp [zLegs, this, hlen, s], ?_⟩
      rw [← hC]; simp [zVal, this, s]
  obtain ⟨L, hL, hlen2, hfee⟩ := hfin
  have h2 : (profit x L : ℚ) ≤ fval x (d + 1) (zLegs s) := by
    have : profit x L ≤ fval x (d + 1) (zLegs s) :=
      le_csSup (hbdd _) ⟨L, hL, hlen2.le, rfl⟩
    exact_mod_cast this
  have h3 : (profit x L : ℚ) = zVal lam s + lam * (zLegs s : ℕ) := by
    simp only [feeVal, hlen2] at hfee; linarith
  refine ⟨fun k => by linarith [h1 k], ?_, ?_⟩ <;> linarith [h1 (zLegs s)]

end Stock
