import Mathlib
import U05C2_Final1

namespace U05C2
open Filter Topology

section
variable {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (γ : ℝ)

theorem nt_le (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) / tpar γ n ≤ (n : ℝ) ^ (γ / (1 + γ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := tpar_ge hγ hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / (1 + γ)) := by positivity
  calc (n : ℝ) / tpar γ n ≤ n / (n : ℝ) ^ (1 / (1 + γ)) := div_le_div_of_nonneg_left hnpos.le hpos ht
    _ = (n : ℝ) ^ (γ / (1 + γ)) := by
        have h1 : γ / (1 + γ) = 1 - 1 / (1 + γ) := by field_simp; ring
        rw [h1, Real.rpow_sub hnpos, Real.rpow_one]

theorem sb_nt (hγ : 0 ≤ γ) : SBnd (γ / (1 + γ)) (fun n => (n : ℝ) / tpar γ n) := by
  intro η hη
  refine ⟨1, zero_le_one, fun n hn => ⟨by positivity, ?_⟩⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) / tpar γ n ≤ (n : ℝ) ^ (γ / (1 + γ)) := nt_le γ hγ hn
    _ ≤ 1 * (n : ℝ) ^ (γ / (1 + γ) + η) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

theorem sb_ell (hγ : 0 ≤ γ) : SBnd (γ / (1 + γ)) (fun n => (PolyFactor.ell n (tpar γ n) : ℝ)) := by
  intro η hη
  refine ⟨2 / η + 3, by positivity, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnt := nt_le γ hγ hn
  have hlog := natlog_le_rpow (a := η) hη n hn
  refine ⟨by positivity, ?_⟩
  have hdiv : ((n / tpar γ n : ℕ) : ℝ) ≤ (n : ℝ) / tpar γ n := Nat.cast_div_le
  have hell : (PolyFactor.ell n (tpar γ n) : ℝ) ≤ ((n : ℝ) / tpar γ n) * ((Nat.log 2 n : ℝ) + 1) + 1 := by
    unfold PolyFactor.ell
    push_cast
    have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hdiv this]
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ (γ / (1 + γ) + η) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hsplit : (n : ℝ) ^ (γ / (1 + γ) + η) = (n : ℝ) ^ (γ / (1 + γ)) * (n : ℝ) ^ η := by
    rw [← Real.rpow_add hnpos]
  have hlg : (Nat.log 2 n : ℝ) + 1 ≤ (2 / η + 2) * (n : ℝ) ^ η := by linarith
  have hnt0 : (0 : ℝ) ≤ (n : ℝ) / tpar γ n := by positivity
  calc (PolyFactor.ell n (tpar γ n) : ℝ) ≤ ((n : ℝ) / tpar γ n) * ((Nat.log 2 n : ℝ) + 1) + 1 := hell
    _ ≤ ((n : ℝ) ^ (γ / (1 + γ))) * ((2 / η + 2) * (n : ℝ) ^ η) + 1 := by
        have := mul_le_mul hnt hlg (by positivity) (by positivity)
        linarith
    _ ≤ (2 / η + 3) * (n : ℝ) ^ (γ / (1 + γ) + η) := by
        rw [hsplit]
        have h0 : 0 ≤ (n : ℝ) ^ (γ / (1 + γ)) * (n : ℝ) ^ η := by positivity
        nlinarith [hp, hsplit ▸ hp]

/-- The grid size is at most the square of the size. -/
theorem GC_le_NN_sq (n : ℕ) : GC D γ n ≤ NN D γ n ^ 2 := by
  unfold GC NN
  split_ifs with h
  · unfold sizeProg
    nlinarith [Nat.zero_le (lenProd (D.S (tpar γ n))), Nat.zero_le (lenProd (D.T (tpar γ n)))]
  · simp

theorem one_le_GC (n : ℕ) (hshape : ∀ t, D.t0 ≤ t → ∀ p ∈ D.S t ++ D.T t, 1 ≤ p.2.1 ∧ 1 ≤ p.2.2) :
    1 ≤ GC D γ n := by
  unfold GC
  split_ifs with h
  · have h1 := lenProd_pos (D.S (tpar γ n)) (fun p hp => (hshape _ h p (List.mem_append_left _ hp)).2)
    have h2 := lenProd_pos (D.T (tpar γ n)) (fun p hp => (hshape _ h p (List.mem_append_right _ hp)).2)
    exact Nat.mul_pos h1 h2
  · exact le_refl 1

theorem sb_dep (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    SBnd 0 (fun n => (Nat.log 2 (GC D γ n) : ℝ) + 2) := by
  intro η hη
  set g := γ / (1 + γ) with hg
  have hg0 : 0 ≤ g := by positivity
  set a := η / (2 * (g + 1)) with ha
  have hapos : 0 < a := by positivity
  obtain ⟨K, hK, hNN⟩ := sb_NN D γ hγ hβ hβγ 1 one_pos
  refine ⟨(2 / a + 2) * K ^ (2 * a), by positivity, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  obtain ⟨hN0, hN1⟩ := hNN n hn
  have hG := one_le_GC D γ n D.shape
  have h1 := natlog_le_rpow hapos (GC D γ n) hG
  have h2 : ((GC D γ n : ℕ) : ℝ) ≤ (NN D γ n : ℝ) ^ 2 := by exact_mod_cast GC_le_NN_sq D γ n
  have h3 : ((GC D γ n : ℕ) : ℝ) ^ a ≤ ((NN D γ n : ℝ) ^ 2) ^ a :=
    Real.rpow_le_rpow (by positivity) h2 hapos.le
  have h4 : ((NN D γ n : ℝ) ^ 2) ^ a ≤ (K * (n : ℝ) ^ (g + 1)) ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    exact Real.rpow_le_rpow (by positivity) hN1 (by positivity)
  have h5 : (K * (n : ℝ) ^ (g + 1)) ^ (2 * a) = K ^ (2 * a) * (n : ℝ) ^ (η) := by
    rw [Real.mul_rpow hK (by positivity), ← Real.rpow_mul hnpos.le]
    congr 2
    rw [ha]; field_simp
  calc (Nat.log 2 (GC D γ n) : ℝ) + 2 ≤ (2 / a + 2) * ((GC D γ n : ℕ) : ℝ) ^ a := h1
    _ ≤ (2 / a + 2) * (K ^ (2 * a) * (n : ℝ) ^ η) := by
        have := h3.trans (h4.trans h5.le)
        gcongr
    _ = _ := by simp; ring

end
end U05C2
