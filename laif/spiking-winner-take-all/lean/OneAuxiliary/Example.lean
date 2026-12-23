import OneAuxiliary.Main

/-!
# Two inputs

For `n = 2` one auxiliary neuron is enough, for every stability time. So the notion of a solution has content, and `3 ≤ n`
is needed in `Net.not_solves`.
-/

namespace OneAuxiliary

open Finset

/-- Output `0` copies input `0`. The inhibitor fires with input `0` and blocks output `1`, which otherwise copies input `1`. -/
noncomputable def pair : Net 2 where
  f x := if 0 < x then 1 else 0
  f_mono := by
    intro x y hxy
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans_le hxy) h2
    · exact zero_le_one
    · exact le_rfl
  f_nonneg x := by split_ifs <;> norm_num
  f_le_one x := by split_ifs <;> norm_num
  inp j i := if j = i then 2 else 0
  inp_nonneg j i := by split_ifs <;> norm_num
  out _ _ := 0
  out_nonneg _ _ := le_rfl
  aux i := if i = 1 then -2 else 0
  aux_sign := Or.inr fun i => by split_ifs <;> norm_num
  bias _ := 1
  rule X _ := if X 0 then 1 else 0
  rule_nonneg X _ := by split_ifs <;> norm_num
  rule_le_one X _ := by split_ifs <;> norm_num

theorem pair_p0 (X Y : Fin 2 → Bool) (s : Bool) : pair.p X Y s 0 = if X 0 then 1 else 0 := by
  unfold Net.p pair
  cases h0 : X 0 <;> cases h1 : X 1 <;> cases s <;> simp [Fin.sum_univ_two, h0, h1] <;> norm_num

theorem pair_p1 (X Y : Fin 2 → Bool) (s : Bool) : pair.p X Y s 1 = if (X 1 && !s) then 1 else 0 := by
  unfold Net.p pair
  cases h0 : X 0 <;> cases h1 : X 1 <;> cases s <;> simp [Fin.sum_univ_two, h0, h1] <;> norm_num

theorem bern_ite {b d : Bool} (h : bern (if b then 1 else 0) d ≠ 0) : d = b := by
  cases b <;> cases d <;> simp_all [bern]

/-- The only possible next configuration. -/
theorem pair_step {X : Fin 2 → Bool} {c c' : Cfg 2} (h : pair.step X c c' ≠ 0) :
    c'.1 0 = X 0 ∧ c'.1 1 = (X 1 && !c.2) ∧ c'.2 = X 0 := by
  unfold Net.step at h
  rw [Fin.prod_univ_two, pair_p0, pair_p1] at h
  have h1 := left_ne_zero_of_mul h
  have h2 : bern (if X 0 then 1 else 0) c'.2 ≠ 0 := right_ne_zero_of_mul h
  exact ⟨bern_ite (left_ne_zero_of_mul h1), bern_ite (right_ne_zero_of_mul h1), bern_ite h2⟩

theorem pair_solves (S : ℕ) : pair.Solves 2 S 0 := by
  intro X c
  rw [sub_zero]
  have k0 := Net.step_nonneg (G := pair) X
  have k1 := Net.sum_step_one (G := pair) X
  let I : Cfg 2 → Prop := fun c => c.1 0 = X 0 ∧ c.1 1 = (X 1 && !X 0) ∧ c.2 = X 0
  have hI : ∀ c c', c.2 = X 0 → pair.step X c c' ≠ 0 → I c' := by
    intro c c' hc h
    obtain ⟨h1, h2, h3⟩ := pair_step h
    exact ⟨h1, by rw [h2, hc], h3⟩
  have hinv : ∀ c, I c → 1 - (0 : ℝ) ≤ ∑ c', pair.step X c c' * ind (I c') := by
    intro c hc
    rw [sub_zero, ← k1 c]
    refine sum_le_sum fun c' _ => ?_
    by_cases h : pair.step X c c' = 0
    · rw [h, zero_mul]
    · rw [ind_pos (hI c c' hc.2.2 h), mul_one]
  have hval : ∀ c, I c → Net.Valid X c.1 := by
    rintro c ⟨h1, h2, -⟩
    cases h0 : X 0
    · cases h3 : X 1
      · refine Or.inr ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> assumption
        · funext i
          fin_cases i
          · exact h1.trans h0
          · exact h2.trans (by rw [h3]; rfl)
      · refine Or.inl ⟨1, h3, ?_⟩
        funext i
        fin_cases i
        · exact h1.trans h0
        · exact h2.trans (by rw [h3, h0]; rfl)
    · refine Or.inl ⟨0, h0, ?_⟩
      funext i
      fin_cases i
      · exact h1.trans h0
      · exact h2.trans (by rw [h0]; cases X 1 <;> rfl)
  have e : 2 + S = S + 1 + 1 := by omega
  rw [e]
  refine le_E_succ k0 k1 fun c₁ hc₁ => le_E_succ k0 k1 fun c₂ hc₂ => ?_
  have hI₂ : I c₂ := hI c₁ c₂ (pair_step hc₁).2.2 hc₂
  have h := persist k0 k1 I le_rfl hinv S S c₂ le_rfl hI₂
  rw [mul_zero, sub_zero] at h
  refine h.trans (E_mono k0 S c₂ fun ω _ => ind_mono fun hall => ⟨2, le_rfl, ?_, fun s hs => ?_⟩)
  · exact hval _ (hall 0 (Nat.zero_le _))
  · have e2 : 2 + s = s + 1 + 1 := by omega
    have a1 := hall s hs
    have a2 := hall 0 (Nat.zero_le _)
    rw [e2]
    show (ω s).1 = (ω 0).1
    funext i
    fin_cases i
    · exact a1.1.trans a2.1.symm
    · exact a1.2.1.trans a2.2.1.symm


/-- Networks exist for every number of inputs: no neuron ever fires. -/
def silent (n : ℕ) : Net n where
  f _ := 0
  f_mono := monotone_const
  f_nonneg _ := le_rfl
  f_le_one _ := zero_le_one
  inp _ _ := 0
  inp_nonneg _ _ := le_rfl
  out _ _ := 0
  out_nonneg _ _ := le_rfl
  aux _ := 0
  aux_sign := Or.inl fun _ => le_rfl
  bias _ := 0
  rule _ _ := 0
  rule_nonneg _ _ := le_rfl
  rule_le_one _ _ := zero_le_one

end OneAuxiliary
