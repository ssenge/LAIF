import Mathlib
import CycC

/-!
Row sums of the Ramanujan-sum Gram matrix.

For `t : ℤ` let `u(t) = c / gcd(t, c)`. The entry `|G_{ij}|` of the Gram matrix of the power basis of
`Q(ζ_c)` is `1/φ(u(i-j))` if `u(i-j)` is squarefree and `0` otherwise. This module shows that the sum of
these entries over any row of an `n × n` matrix, `n = φ(c) ≤ c`, is at most `rowSumBound c`.
-/

open Finset
namespace U12L12

/-- `u(t) = c / gcd(t, c)`. -/
def uOf (c : ℕ) (t : ℤ) : ℕ := c / Nat.gcd t.natAbs c

/-- The absolute value of the Gram entry at difference `t`: `1/φ(u)` for squarefree `u = u(t)`, else `0`. -/
noncomputable def ramAbs (c : ℕ) (t : ℤ) : ℝ :=
  if Squarefree (uOf c t) then 1 / ((uOf c t).totient : ℝ) else 0

lemma ramAbs_nonneg (c : ℕ) (t : ℤ) : 0 ≤ ramAbs c t := by
  unfold ramAbs; split_ifs <;> positivity

lemma uOf_dvd (c : ℕ) (t : ℤ) : uOf c t ∣ c :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- Number of integers `t` with `|t| < n` divisible by `d > 0` is at most `2(n/d) + 1`. -/
lemma card_multiples_le (n d : ℕ) (hd : 0 < d) :
    (((Finset.Ioo (-(n:ℤ)) n).filter (fun t : ℤ => (d:ℤ) ∣ t)).card : ℝ) ≤ 2 * ((n / d : ℕ) : ℝ) + 1 := by
  set m : ℕ := n / d with hm
  have hsub : (Finset.Ioo (-(n:ℤ)) n).filter (fun t : ℤ => (d:ℤ) ∣ t) ⊆
      (Finset.Icc (-(m:ℤ)) m).image (fun k : ℤ => (d:ℤ) * k) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Ioo] at ht
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := ht
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_Icc]
    have hd' : (0:ℤ) < d := by exact_mod_cast hd
    have key : ∀ k : ℤ, 0 ≤ k → (d:ℤ) * k < n → k ≤ (m:ℤ) := by
      intro k hk h
      have : k.toNat * d < n := by
        have : ((k.toNat * d : ℕ) : ℤ) < n := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg hk]; linarith
        exact_mod_cast this
      have h3 : k.toNat ≤ m := by
        rw [hm]; exact (Nat.le_div_iff_mul_le hd).2 this.le
      have : (k.toNat : ℤ) ≤ m := by exact_mod_cast h3
      rwa [Int.toNat_of_nonneg hk] at this
    clear_value m
    clear hm
    constructor
    · by_contra hk
      push Not at hk
      have := key (-k) (by omega) (by linarith)
      omega
    · by_contra hk
      push Not at hk
      have := key k (by
        by_contra hneg; push Not at hneg; omega) h2
      omega
  calc (((Finset.Ioo (-(n:ℤ)) n).filter (fun t : ℤ => (d:ℤ) ∣ t)).card : ℝ)
      ≤ (((Finset.Icc (-(m:ℤ)) m).image (fun k : ℤ => (d:ℤ) * k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((Finset.Icc (-(m:ℤ)) m).card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ = 2 * (m : ℝ) + 1 := by
        rw [Int.card_Icc]
        have : ((m:ℤ) + 1 - (-(m:ℤ))).toNat = 2 * m + 1 := by omega
        rw [this]; push_cast; ring

/-- Fibre count: at most `2u + 1` integers `t` with `|t| < n ≤ c` have `u(t) = u`. -/
lemma fiber_card_le (c n u : ℕ) (hc : 0 < c) (hn : n ≤ c) (hu : u ∣ c) :
    ((((Finset.Ioo (-(n:ℤ)) n)).filter (fun t : ℤ => uOf c t = u)).card : ℝ) ≤ 2 * u + 1 := by
  obtain ⟨d, hd⟩ := hu
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; omega
    · exact h
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; omega
    · exact h
  -- uOf = u means gcd = d
  have hsub : ((Finset.Ioo (-(n:ℤ)) n)).filter (fun t : ℤ => uOf c t = u) ⊆
      (Finset.Ioo (-(n:ℤ)) n).filter (fun t : ℤ => (d:ℤ) ∣ t) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    have h1 : c / Nat.gcd t.natAbs c = u := ht.2
    have h2 : Nat.gcd t.natAbs c = d := by
      have hgd : Nat.gcd t.natAbs c ∣ c := Nat.gcd_dvd_right _ _
      have e : c = Nat.gcd t.natAbs c * u := by
        rw [← h1]; exact (Nat.mul_div_cancel' hgd).symm
      have : u * d = u * Nat.gcd t.natAbs c := by
        rw [← hd]; rw [e] at *; nlinarith [e]
      exact (Nat.eq_of_mul_eq_mul_left hupos this).symm
    have : d ∣ t.natAbs := h2 ▸ Nat.gcd_dvd_left _ _
    exact Int.natCast_dvd.2 this
  have hc1 := card_multiples_le n d hdpos
  have hnd : ((n / d : ℕ) : ℝ) ≤ u := by
    have : n / d ≤ u := by
      rw [Nat.div_le_iff_le_mul_add_pred hdpos]
      nlinarith [hd]
    exact_mod_cast this
  calc _ ≤ ((((Finset.Ioo (-(n:ℤ)) n)).filter (fun t : ℤ => (d:ℤ) ∣ t)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := by linarith


/-- Squarefree divisors of `c`. -/
def sqfDiv (c : ℕ) : Finset ℕ := c.divisors.filter Squarefree

/-- The term of `rowSumBound` at a set of primes. -/
noncomputable def hTerm (s : Finset ℕ) : ℝ :=
  2 * ∏ p ∈ s, (p:ℝ) / ((p - 1 : ℕ) : ℝ) + ∏ p ∈ s, 1 / ((p - 1 : ℕ) : ℝ)

lemma hTerm_nonneg (s : Finset ℕ) : 0 ≤ hTerm s := by
  unfold hTerm
  have h1 : 0 ≤ ∏ p ∈ s, (p:ℝ) / ((p - 1 : ℕ) : ℝ) := Finset.prod_nonneg (fun p _ => by positivity)
  have h2 : 0 ≤ ∏ p ∈ s, 1 / ((p - 1 : ℕ) : ℝ) := Finset.prod_nonneg (fun p _ => by positivity)
  linarith

lemma sqf_term (u : ℕ) (hu : Squarefree u) :
    (2 * (u:ℝ) + 1) / (u.totient : ℝ) = hTerm u.primeFactors := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hphi : (u.totient : ℝ) = ∏ p ∈ u.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have h := Nat.totient_eq_div_primeFactors_mul u
    rw [Nat.prod_primeFactors_of_squarefree hu, Nat.div_self (Nat.pos_of_ne_zero hu0), one_mul] at h
    rw [h]; push_cast; rfl
  have hprod : (u:ℝ) = ∏ p ∈ u.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hu]
  unfold hTerm
  rw [hphi, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one, ← hprod, ← hphi]
  rw [add_div, mul_div_assoc]

lemma sum_sqf_le (c : ℕ) :
    ∑ u ∈ sqfDiv c, (2 * (u:ℝ) + 1) / (u.totient : ℝ) ≤ CycC.rowSumBound c := by
  have h1 : ∑ u ∈ sqfDiv c, (2 * (u:ℝ) + 1) / (u.totient : ℝ) =
      ∑ u ∈ sqfDiv c, hTerm u.primeFactors := by
    refine Finset.sum_congr rfl (fun u hu => ?_)
    exact sqf_term u (Finset.mem_filter.1 hu).2
  rw [h1]
  have hinj : Set.InjOn (fun u : ℕ => u.primeFactors) (sqfDiv c : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    simp only at hab
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', hab]
  rw [← Finset.sum_image (f := hTerm) (g := fun u : ℕ => u.primeFactors) hinj]
  unfold CycC.rowSumBound
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := c.primeFactors.powerset) ?_
    (fun s _ _ => hTerm_nonneg s)).trans (le_of_eq ?_)
  · intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rw [Finset.mem_powerset]
    have hu' := Finset.mem_filter.1 hu
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hu'.1) (Nat.mem_divisors.1 hu'.1).2
  · rfl

/-- Row-sum bound. -/
theorem rowsum_le (c : ℕ) (hc : 0 < c) (n : ℕ) (hn : n ≤ c) (i : Fin n) :
    ∑ j : Fin n, ramAbs c ((i : ℤ) - j) ≤ CycC.rowSumBound c := by
  -- Step A: injection into the window
  have hA : ∑ j : Fin n, ramAbs c ((i : ℤ) - j) ≤ ∑ t ∈ Finset.Ioo (-(n:ℤ)) n, ramAbs c t := by
    have hinj : Function.Injective (fun j : Fin n => (i : ℤ) - j) := by
      intro a b h; simp only at h; ext; omega
    rw [← Finset.sum_image (f := ramAbs c) (g := fun j : Fin n => (i : ℤ) - j) (fun a _ b _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => ramAbs_nonneg c t)
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨j, _, rfl⟩ := ht
    rw [Finset.mem_Ioo]
    have := i.2; have := j.2
    omega
  refine hA.trans ?_
  -- Step B: fibres
  set W := Finset.Ioo (-(n:ℤ)) n with hW
  have hB : ∑ t ∈ W, ramAbs c t = ∑ t ∈ W.filter (fun t => Squarefree (uOf c t)), 1 / ((uOf c t).totient : ℝ) := by
    unfold ramAbs
    rw [Finset.sum_filter]
  rw [hB]
  have hmaps : ∀ t ∈ W.filter (fun t => Squarefree (uOf c t)), uOf c t ∈ sqfDiv c := by
    intro t ht
    rw [Finset.mem_filter] at ht
    unfold sqfDiv
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨uOf_dvd c t, hc.ne'⟩, ht.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (Finset.sum_le_sum (fun u hu => ?_)) (sum_sqf_le c)
  have hu' := Finset.mem_filter.1 hu
  have hudvd : u ∣ c := Nat.dvd_of_mem_divisors hu'.1
  have hfib : (W.filter (fun t => Squarefree (uOf c t))).filter (fun t => uOf c t = u) =
      W.filter (fun t => uOf c t = u) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hu'.2⟩, h3⟩
  rw [Finset.sum_congr rfl (g := fun _ => 1 / (u.totient : ℝ))
    (fun t ht => by rw [(Finset.mem_filter.1 ht).2]), Finset.sum_const, nsmul_eq_mul, hfib]
  have hcard := fiber_card_le c n u hc hn hudvd
  have hphi : (0:ℝ) < u.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_mem_divisors hu'.1)
  calc _ ≤ (2 * (u:ℝ) + 1) * (1 / (u.totient : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end U12L12
