import VaryingLatencyNot.Slow

/-!
# Input on: bunching the spikes

A plan gives firing times to the neurons of a set `F`. There are latencies for which every excitatory neuron of `F` fires at its
time, whatever the input does, and every neuron of `F` fires at least once. This also holds if more neurons fire in round `0`.
-/

noncomputable section

namespace VaryingLatencyNot

open Finset Classical

variable {V : Type*} [Fintype V]

/-- The rounds in which a neuron that starts at `t` surely fires and whose spikes can arrive in round `p`. -/
def spk (L t : ℕ) (strong : Prop) (p : ℕ) : Finset ℕ :=
  (range p).filter fun s => (s = t ∨ (strong ∧ t ≤ s ∧ s + 2 ≤ t + L)) ∧ p ≤ s + L

/-- The weight that can be made to arrive at `u` in round `p`. -/
def burst (w : V → V → ℝ) (b : V → ℝ) (L : ℕ) (F : Finset V) (t : V → ℕ) (p : ℕ) (u : V) : ℝ :=
  ∑ v, if v ∈ F ∧ Exc w v then w v u * ((spk L (t v) (Strong w b v) p).card : ℝ) else 0

/-- Planned firing times `t` for the neurons of `F`, in the order given by `r`. -/
structure Plan (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x : V) (L : ℕ) (F : Finset V) (t r : V → ℕ) : Prop where
  hx : x ∉ F
  hS : ∀ v ∈ S, v ≠ x → v ∈ F
  hb : ∀ v, v ≠ x → b v ≤ 0 → v ∈ F
  ht : ∀ v ∈ F, t v ≤ 8 * F.card
  hr : ∀ v ∈ F, r v < F.card
  ok : ∀ u ∈ F, (u ∈ S ∧ t u = 0) ∨
    (1 ≤ t u ∧ b u ≤ burst w b L (F.filter fun v => r v < r u) t (t u) u)

theorem mod_shift {L s a : ℕ} (hL : 0 < L) (ha : a < L) : (s + 2 + (a + L - (s + 2) % L) % L) % L = a := by
  have hc := Nat.mod_lt (s + 2) hL
  have h1 := Nat.div_add_mod (s + 2) L
  have : s + 2 + (a + L - (s + 2) % L) = a + L * ((s + 2) / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [Nat.add_mod_mod, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem mod_ne {L t k : ℕ} (h0 : 0 < k) (hk : k < L) : (t + k) % L ≠ t % L := by
  intro h
  have h1 : t ≡ t + k [MOD L] := h.symm
  have h2 := (Nat.modEq_iff_dvd' (Nat.le_add_right t k)).1 h1
  rw [Nat.add_sub_cancel_left] at h2
  have := Nat.le_of_dvd h0 h2
  omega

variable {w : V → V → ℝ} {b : V → ℝ} {S : Finset V} {x : V} {L : ℕ}

theorem plan_fires (hL : 2 ≤ L) (hw : Signed w) {F : Finset V} {t r : V → ℕ} (hP : Plan w b S x L F t r)
    {S' : Finset V} (hS' : S ⊆ S') (X : ℕ → Prop) : ∃ l : V → V → ℕ → ℕ, (∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) ∧
      ∀ u ∈ F, ∃ τ, Fires w b S' x X l τ u := by
  let l : V → V → ℕ → ℕ := fun u v s =>
    if v ∈ F then (if Exc w u then (if s < t v ∧ t v ≤ s + L then t v - s else 1)
      else (t v % L + L - (s + 2) % L) % L + 1) else 1
  have hl : ∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L := by
    intro u v s
    have h1 := Nat.mod_lt (t v % L + L - (s + 2) % L) (show 0 < L by omega)
    simp only [l]
    split_ifs <;> omega
  refine ⟨l, hl, ?_⟩
  set Fi := Fires w b S' x X l with hFi
  -- inhibitory spikes arrive only in rounds that are `t v - 1` modulo `L`
  have hinh : ∀ v ∈ F, ∀ u, u ≠ v → ¬ Exc w u → ∀ τ, (τ + 2) % L ≠ t v % L → arr w l Fi τ u v = 0 := by
    intro v hv u huv hu τ hτ
    refine arr_eq_zero fun s _ hs2 _ => hτ ?_
    rw [lat, if_neg huv] at hs2
    simp only [l, if_pos hv, if_neg hu] at hs2
    have h1 := mod_shift (s := s) (show 0 < L by omega) (Nat.mod_lt (t v) (show 0 < L by omega))
    rw [← h1]
    congr 1
    omega
  have main : ∀ n, ∀ u ∈ F, r u = n → (Exc w u → Fi (t u) u ∧
      (Strong w b u → ∀ s, t u ≤ s → s + 2 ≤ t u + L → Fi s u)) ∧ ∃ τ, Fi τ u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro u hu hn
    have hux : u ≠ x := fun h => hP.hx (h ▸ hu)
    have first : Fi (t u) u ∨ (¬ Exc w u ∧ ∃ τ, Fi τ u) := by
      rcases hP.ok u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h2, hFi, fires_zero hux]; exact hS' h1
      · obtain ⟨τ, hτ⟩ : ∃ τ, t u = τ + 1 := ⟨t u - 1, by omega⟩
        by_cases hself : ¬ Exc w u ∧ Fi τ u
        · right; exact ⟨hself.1, τ, hself.2⟩
        left
        rw [hτ, hFi, fires_succ hux, ← hFi]
        refine h2.trans (sum_le_sum fun v _ => ?_)
        by_cases hv : v ∈ F.filter (fun v => r v < r u) ∧ Exc w v
        · rw [if_pos hv]
          obtain ⟨hvF, hvr⟩ := mem_filter.1 hv.1
          have hvu : v ≠ u := fun h => by rw [h] at hvr; exact lt_irrefl _ hvr
          have hiv := (ih (r v) (hn ▸ hvr) v hvF rfl).1 hv.2
          refine le_arr (hv.2 u) _ fun s hs => ?_
          rw [spk, mem_filter, mem_range] at hs
          obtain ⟨hs1, hs2, hs3⟩ := hs
          refine ⟨by omega, ?_, ?_⟩
          · rw [lat, if_neg hvu]
            simp only [l, if_pos hu, if_pos hv.2, if_pos (And.intro hs1 hs3)]
            omega
          · rcases hs2 with h | ⟨h3, h4, h5⟩
            · rw [h]; exact hiv.1
            · exact hiv.2 h3 s h4 h5
        · rw [if_neg hv]
          by_cases hev : Exc w v
          · exact arr_nonneg (hev u)
          · by_cases hvu : v = u
            · subst hvu
              refine le_of_eq (arr_eq_zero fun s _ hs2 hfs => hself ⟨hev, ?_⟩).symm
              rw [lat, if_pos rfl] at hs2
              have : s = τ := by omega
              exact this ▸ hfs
            · refine le_of_eq (hinh u hu v hvu hev τ ?_).symm
              rw [hτ]
              exact mod_ne (t := τ + 1) (k := 1) one_pos (by omega)
    refine ⟨fun heu => ?_, first.elim (fun h => ⟨_, h⟩) (fun h => h.2)⟩
    have hf : Fi (t u) u := first.resolve_right fun h => h.1 heu
    refine ⟨hf, fun hsu s hs => ?_⟩
    induction s, hs using Nat.le_induction with
    | base => intro _; exact hf
    | succ s hs ihs =>
      intro hs2
      have hfs := ihs (by omega)
      rw [hFi, fires_succ hux, ← hFi]
      have h1 : w u u ≤ arr w l Fi s u u := by
        have := le_arr (l := l) (F := Fi) (τ := s) (heu u) {s} (fun s' hs' => by
          rw [mem_singleton] at hs'; subst hs'
          exact ⟨le_refl _, by rw [lat, if_pos rfl], hfs⟩)
        simpa using this
      refine (show b u ≤ w u u from hsu).trans (h1.trans ?_)
      refine single_le_sum (f := fun v => arr w l Fi s v u) (fun v _ => ?_) (mem_univ u)
      by_cases hev : Exc w v
      · exact arr_nonneg (hev u)
      · have hvu : v ≠ u := fun h => hev (h ▸ heu)
        refine le_of_eq (hinh u hu v hvu hev s ?_).symm
        have : s + 2 = t u + (s + 2 - t u) := by omega
        rw [this]
        exact mod_ne (by omega) (by omega)
  exact fun u hu => (main (r u) u hu rfl).2

end VaryingLatencyNot
