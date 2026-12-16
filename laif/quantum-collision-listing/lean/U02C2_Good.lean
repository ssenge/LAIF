import U02C2_Stats
import U02C2_Arith
import CollListMain

/-!
# The good event for a uniform function

For a uniform function `f : [N] → [M]` with `M = ⌈N²/K⌉` the event `G` that the number of colliding pairs lies
in `[demand K, K]` and that no three points share a value has probability at least `1/28`.
-/

namespace U02C2

open CollListMain

section
variable {N M K : ℕ} [NeZero M]

/-- The good event. -/
def Good (K : ℕ) (f : Fin N → Fin M) : Prop := demand K ≤ Z f ∧ Z f ≤ K ∧ T3 f = 0

theorem Pr_union3 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {A X B C : Ω → Prop}
    (h : ∀ ω, A ω → X ω ∨ B ω ∨ C ω) : Pr A ≤ Pr X + Pr B + Pr C := by
  have h1 := Pr_mono (A := A) (B := fun ω => X ω ∨ (B ω ∨ C ω)) (fun ω hω => by
    rcases h ω hω with h | h | h <;> simp [h])
  have h2 := Pr_union_le X (fun ω => B ω ∨ C ω)
  have h3 := Pr_union_le B C
  linarith

theorem Pr_union4 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {A X B C D : Ω → Prop}
    (h : ∀ ω, A ω → X ω ∨ B ω ∨ C ω ∨ D ω) : Pr A ≤ Pr X + Pr B + Pr C + Pr D := by
  have h1 := Pr_mono (A := A) (B := fun ω => X ω ∨ (B ω ∨ (C ω ∨ D ω))) (fun ω hω => by
    rcases h ω hω with h | h | h | h <;> simp [h])
  have h2 := Pr_union_le X (fun ω => B ω ∨ (C ω ∨ D ω))
  have h3 := Pr_union_le B (fun ω => C ω ∨ D ω)
  have h4 := Pr_union_le C D
  linarith

theorem Pr_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : Pr (fun _ : Ω => True) = 1 := by
  have := E_const (Ω := Ω) 1
  simpa [Pr] using this

/-- Variance bound: `E (Z - μ)^2 ≤ μ`. -/
theorem var_le (hM : 0 < M) :
    E (fun f : Fin N → Fin M => ((Z f : ℝ) - (N.choose 2 : ℝ) / M)^2) ≤ (N.choose 2 : ℝ) / M := by
  set μ : ℝ := (N.choose 2 : ℝ) / M with hμ
  have h1 : E (fun f : Fin N → Fin M => ((Z f : ℝ) - μ)^2) =
      E (fun f : Fin N → Fin M => (Z f : ℝ)^2) - μ^2 := by
    have e : (fun f : Fin N → Fin M => ((Z f : ℝ) - μ)^2) =
        fun f => ((Z f : ℝ)^2 - 2 * μ * (Z f : ℝ)) + μ^2 := by
      funext f; ring
    rw [e, E_add, E_sub, E_mul_left, E_const, E_Z]
    ring
  rw [h1]
  have := E_Z_sq (N := N) (M := M)
  linarith


theorem ED2_le : E (fun f : Fin N → Fin M => (D2 f : ℝ)) ≤
    ((N.choose 2 : ℝ) / M)^2 / 2 := by
  have hM : (0:ℝ) < M := card_fin_pos
  rw [E_D2]
  have := Nat.choose_le_pow_div (α := ℝ) 2 (N.choose 2)
  norm_num [Nat.factorial] at this
  calc _ ≤ ((N.choose 2 : ℝ)^2 / 2) / (M:ℝ)^2 := div_le_div_of_nonneg_right this (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem ED3_le : E (fun f : Fin N → Fin M => (D3 f : ℝ)) ≤
    ((N.choose 2 : ℝ) / M)^3 / 6 := by
  have hM : (0:ℝ) < M := card_fin_pos
  refine E_D3_le.trans ?_
  have := Nat.choose_le_pow_div (α := ℝ) 3 (N.choose 2)
  norm_num [Nat.factorial] at this
  calc _ ≤ ((N.choose 2 : ℝ)^3 / 6) / (M:ℝ)^3 := div_le_div_of_nonneg_right this (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem PrZ_ge (h : Reg N M K) :
    (K:ℝ) / (K + 4) ≤ Pr (fun f : Fin N → Fin M => 1 ≤ Z f) := by
  have hM : (0:ℝ) < M := card_fin_pos
  set μ : ℝ := (N.choose 2 : ℝ) / M with hμ
  have h1 := h.mu_ge
  have hK : (1:ℝ) ≤ K := by exact_mod_cast h.hK
  have hμpos : 0 < μ := by rw [hμ] at *; linarith
  have hsm := second_moment (fun f : Fin N → Fin M => Z f)
  rw [E_Z] at hsm
  have hz2 := E_Z_sq (N := N) (M := M)
  set p := Pr (fun f : Fin N → Fin M => 1 ≤ Z f) with hp
  have hp0 : 0 ≤ p := Pr_nonneg _
  have h2 : μ ^ 2 ≤ (μ + μ^2) * p := by
    calc μ^2 ≤ _ := hsm
      _ ≤ (μ + μ^2) * p := mul_le_mul_of_nonneg_right hz2 hp0
  have h3 : μ ≤ (1 + μ) * p := by
    have : μ * μ ≤ (μ * (1 + μ)) * p := by nlinarith
    have := le_of_mul_le_mul_left (by nlinarith : μ * μ ≤ μ * ((1 + μ) * p)) hμpos
    exact this
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem Pr_T3_le (h : Reg N M K) :
    Pr (fun f : Fin N → Fin M => (1:ℝ) ≤ (T3 f : ℝ)) ≤ 1 / 60 := by
  have := markov (X := fun f : Fin N → Fin M => (T3 f : ℝ)) (fun _ => Nat.cast_nonneg _)
    (a := 1) one_pos
  rw [E_T3] at this
  have h2 := h.ET3_le
  simpa using this.trans (by simpa using h2)

theorem T3_zero_or {f : Fin N → Fin M} : T3 f = 0 ∨ (1:ℝ) ≤ (T3 f : ℝ) := by
  rcases Nat.eq_zero_or_pos (T3 f) with h | h
  · exact Or.inl h
  · exact Or.inr (by exact_mod_cast h)


theorem Pr_good (h : Reg N M K) : 1 / 28 ≤ Pr (fun f : Fin N → Fin M => Good K f) := by
  have hM : (0:ℝ) < M := card_fin_pos
  set μ : ℝ := (N.choose 2 : ℝ) / M with hμ
  have hμ1 : (K:ℝ) / 4 ≤ μ := h.mu_ge
  have hμ2 : μ ≤ (K:ℝ) / 2 := h.mu_le
  have hK1 : 1 ≤ K := h.hK
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK1
  set V : ℝ := E (fun f : Fin N → Fin M => ((Z f : ℝ) - μ)^2) with hV
  have hV0 : 0 ≤ V := E_nonneg fun _ => sq_nonneg _
  have hVμ : V ≤ μ := var_le (NeZero.pos M)
  have hT := Pr_T3_le h
  have hprob := cor2_prob (K := K) (μ := μ) (V := V) (loss := 1/60) hK1 hμ1 hμ2 hVμ hV0
    (by norm_num)
  have hZ1 := PrZ_ge h
  have hEZ : E (fun f : Fin N → Fin M => (Z f : ℝ)) = μ := E_Z
  suffices hs : goodMass K μ V - 1/60 ≤ Pr (fun f : Fin N → Fin M => Good K f) by linarith
  have hT0 : ∀ f : Fin N → Fin M, ¬ ((1:ℝ) ≤ (T3 f : ℝ)) → T3 f = 0 := fun f hf => by
    rcases T3_zero_or (f := f) with h0 | h0
    · exact h0
    · exact absurd h0 hf
  unfold goodMass
  split_ifs with h64 h1 h2
  · -- K ≥ 64
    have h64' : (64:ℝ) ≤ K := by exact_mod_cast h64
    have hdem : demand K = ⌈(K:ℝ)/8⌉₊ := by unfold demand; simp [h64]
    have hμpos : 0 < μ := by linarith
    have hc1 := chebyshev (fun f : Fin N → Fin M => (Z f : ℝ)) μ (t := μ/2) (by positivity)
    have hc2 := chebyshev (fun f : Fin N → Fin M => (Z f : ℝ)) μ (t := (K:ℝ) - μ) (by linarith)
    have hcov := Pr_union4 (A := fun _ : Fin N → Fin M => True)
      (X := fun f => Good K f) (B := fun f => μ/2 ≤ |(Z f : ℝ) - μ|)
      (C := fun f => (K:ℝ) - μ ≤ |(Z f : ℝ) - μ|) (D := fun f => (1:ℝ) ≤ (T3 f : ℝ))
      (by
        intro f _
        by_contra hcon
        push_neg at hcon
        obtain ⟨hG, hb1, hb2, hp⟩ := hcon
        have h0 := hT0 f (not_le.2 hp)
        rw [abs_lt] at hb1 hb2
        apply hG
        refine ⟨?_, ?_, h0⟩
        · rw [hdem]; exact Nat.ceil_le.2 (by linarith [hb1.1])
        · have : (Z f : ℝ) < K := by linarith [hb2.2]
          exact_mod_cast this.le)
    rw [Pr_true] at hcov
    have e1 : V / (μ/2)^2 = 4 * V / μ^2 := by field_simp; norm_num
    rw [e1] at hc1
    linarith
  · -- K = 1
    subst h1
    have hdem : demand 1 = 1 := by simp [demand]
    have hμ2' : μ ≤ 1/2 := by simpa using hμ2
    have hmk := markov (X := fun f : Fin N → Fin M => (D2 f : ℝ)) (fun _ => Nat.cast_nonneg _)
      (a := 1) one_pos
    have hD2 : E (fun f : Fin N → Fin M => (D2 f : ℝ)) ≤ 1/8 := by
      have := ED2_le (N := N) (M := M)
      have hμ0 : 0 ≤ μ := by linarith
      nlinarith
    have hcov := Pr_union3 (A := fun f : Fin N → Fin M => 1 ≤ Z f)
      (X := fun f => Good 1 f) (B := fun f => (1:ℝ) ≤ (D2 f : ℝ))
      (C := fun f => (1:ℝ) ≤ (T3 f : ℝ))
      (by
        intro f hf
        by_contra hcon
        push_neg at hcon
        obtain ⟨hG, hb, hp⟩ := hcon
        have h0 := hT0 f (not_le.2 hp)
        apply hG
        refine ⟨by rw [hdem]; exact hf, ?_, h0⟩
        by_contra hz
        have := D2_pos (f := f) (by omega)
        have : (1:ℝ) ≤ (D2 f : ℝ) := by exact_mod_cast this
        linarith)
    simp only [div_one] at hmk
    have : (1:ℝ) / ((1:ℕ) + 4) ≤ Pr (fun f : Fin N → Fin M => 1 ≤ Z f) := by simpa using hZ1
    norm_num at this ⊢
    linarith
  · -- K = 2
    subst h2
    have hdem : demand 2 = 1 := by simp [demand]
    have hμ2' : μ ≤ 1 := by simpa using hμ2
    have hmk := markov (X := fun f : Fin N → Fin M => (D3 f : ℝ)) (fun _ => Nat.cast_nonneg _)
      (a := 1) one_pos
    have hD3 : E (fun f : Fin N → Fin M => (D3 f : ℝ)) ≤ 1/6 := by
      have := ED3_le (N := N) (M := M)
      have hμ0 : 0 ≤ μ := by linarith
      have : μ^3 ≤ 1 := pow_le_one₀ hμ0 hμ2'
      linarith
    have hcov := Pr_union3 (A := fun f : Fin N → Fin M => 1 ≤ Z f)
      (X := fun f => Good 2 f) (B := fun f => (1:ℝ) ≤ (D3 f : ℝ))
      (C := fun f => (1:ℝ) ≤ (T3 f : ℝ))
      (by
        intro f hf
        by_contra hcon
        push_neg at hcon
        obtain ⟨hG, hb, hp⟩ := hcon
        have h0 := hT0 f (not_le.2 hp)
        apply hG
        refine ⟨by rw [hdem]; exact hf, ?_, h0⟩
        by_contra hz
        have := D3_pos (f := f) h0 (by omega)
        have : (1:ℝ) ≤ (D3 f : ℝ) := by exact_mod_cast this
        linarith)
    simp only [div_one] at hmk
    have : (2:ℝ) / ((2:ℕ) + 4) ≤ Pr (fun f : Fin N → Fin M => 1 ≤ Z f) := by simpa using hZ1
    norm_num at this ⊢
    linarith
  · -- 3 ≤ K < 64
    have hdem : demand K = 1 := by unfold demand; simp [h64]
    have hKpos : (0:ℝ) < K := by linarith
    have hmk := markov (X := fun f : Fin N → Fin M => (Z f : ℝ)) (fun _ => Nat.cast_nonneg _)
      (a := (K:ℝ) + 1) (by linarith)
    rw [hEZ] at hmk
    have hb : μ / ((K:ℝ) + 1) ≤ (K:ℝ) / (2 * K + 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hcov := Pr_union3 (A := fun f : Fin N → Fin M => 1 ≤ Z f)
      (X := fun f => Good K f) (B := fun f => (K:ℝ) + 1 ≤ (Z f : ℝ))
      (C := fun f => (1:ℝ) ≤ (T3 f : ℝ))
      (by
        intro f hf
        by_contra hcon
        push_neg at hcon
        obtain ⟨hG, hb', hp⟩ := hcon
        have h0 := hT0 f (not_le.2 hp)
        apply hG
        refine ⟨by rw [hdem]; exact hf, ?_, h0⟩
        have : (Z f : ℝ) < K + 1 := hb'
        have : Z f < K + 1 := by exact_mod_cast this
        omega)
    linarith

end

end U02C2
