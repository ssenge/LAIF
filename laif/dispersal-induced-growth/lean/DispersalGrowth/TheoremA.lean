import DispersalGrowth.ExpBound
import DispersalGrowth.Itinerary

/-!
# The itinerary bound for the growth rate

`Λ(m, T) ≤ μ(U)` for all `m > 0`, `T > 0`, and the bound `(a + b)/2` for the three-patch system.
Matrices are indexed `M j i` = "to j, from i". Seasons are `Fin K`; season step `q : ℕ` has season `q mod K`.
-/

namespace DispersalGrowth
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Season exponential of `diag r + m L` over a season of length `τ`. -/
noncomputable def seasonExp (r : n → ℝ) (L : Matrix n n ℝ) (m τ : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (τ • (Matrix.diagonal r + m • L))

/-- Monodromy matrix over one period `T`: season `0` acts first. -/
noncomputable def monodromy {K : ℕ} (σ : Fin K → ℝ) (r : Fin K → n → ℝ) (L : Fin K → Matrix n n ℝ)
    (m T : ℝ) : Matrix n n ℝ :=
  (List.ofFn fun k : Fin K => seasonExp (r k) (L k) m (σ k * T)).reverse.prod

/-- Spectral radius of a real matrix, over the complex numbers. -/
noncomputable def rho (A : Matrix n n ℝ) : ℝ := (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal

/-- Growth rate `Λ(m, T) = (1/T) log ρ(Φ(T))`. -/
noncomputable def growthRate {K : ℕ} (σ : Fin K → ℝ) (r : Fin K → n → ℝ) (L : Fin K → Matrix n n ℝ)
    (m T : ℝ) : ℝ := Real.log (rho (monodromy σ r L m T)) / T

/-- `u_k(j, i)`: the best rate among patches on a migration route from `i` to `j` in a season. -/
noncomputable def bestRate (r : n → ℝ) (L : Matrix n n ℝ) (j i : n) : ℝ :=
  sSup (r '' {l | Reach L i l ∧ Reach L l j})

/-- Closed itinerary over `N` periods: the patches at the season boundaries, each step along a migration route. -/
def IsClosedItinerary {K : ℕ} [NeZero K] (L : Fin K → Matrix n n ℝ) (N : ℕ) (p : ℕ → n) : Prop :=
  p (K * N) = p 0 ∧ ∀ q < K * N, Reach (L (Fin.ofNat K q)) (p q) (p (q + 1))

/-- Total weight of an itinerary, seasons weighted with their relative lengths. -/
noncomputable def itineraryWeight {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) (N : ℕ) (p : ℕ → n) : ℝ :=
  ∑ q ∈ Finset.range (K * N),
    σ (Fin.ofNat K q) * bestRate (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) (p (q + 1)) (p q)

/-- `μ(U)`: the largest mean weight per period of a closed itinerary (the maximal cycle mean of the max-plus product
of the season matrices). -/
noncomputable def cycleMean {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) : ℝ :=
  sSup {x | ∃ (N : ℕ) (p : ℕ → n), 0 < N ∧ IsClosedItinerary L N p ∧ x = itineraryWeight σ r L N p / N}

/-! ### Bounds on itinerary weights -/

theorem abs_bestRate_le (r : n → ℝ) (L : Matrix n n ℝ) (j i : n) :
    |bestRate r L j i| ≤ ∑ l, |r l| := by
  have hb : ∀ l, |r l| ≤ ∑ l, |r l| := fun l =>
    Finset.single_le_sum (f := fun l => |r l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have h0 : 0 ≤ ∑ l, |r l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold bestRate
  rcases (r '' {l | Reach L i l ∧ Reach L l j}).eq_empty_or_nonempty with h | h
  · rw [h, Real.sSup_empty, abs_zero]; exact h0
  · rw [abs_le]
    constructor
    · obtain ⟨x, l, hl, rfl⟩ := h
      exact le_trans (neg_le_neg (hb l)) (le_trans (neg_abs_le _)
        (le_csSup (Set.toFinite _).bddAbove ⟨l, hl, rfl⟩))
    · refine csSup_le h ?_
      rintro x ⟨l, -, rfl⟩
      exact (le_abs_self _).trans (hb l)

/-- A bound on the absolute weight of one period. -/
noncomputable def periodBound {K : ℕ} (σ : Fin K → ℝ) (r : Fin K → n → ℝ) : ℝ :=
  ∑ k, |σ k| * ∑ l, |r k l|

theorem periodBound_nonneg {K : ℕ} (σ : Fin K → ℝ) (r : Fin K → n → ℝ) : 0 ≤ periodBound σ r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem ofNat_period {K : ℕ} [NeZero K] (s q : ℕ) : Fin.ofNat K (K * s + q) = Fin.ofNat K q := by
  apply Fin.ext
  simp [Fin.val_ofNat, Nat.mul_add_mod]

theorem itineraryWeight_le {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) (N : ℕ) (p : ℕ → n) :
    itineraryWeight σ r L N p ≤ N * periodBound σ r := by
  set g : ℕ → ℝ := fun q => |σ (Fin.ofNat K q)| * ∑ l, |r (Fin.ofNat K q) l|
  have h1 : itineraryWeight σ r L N p ≤ ∑ q ∈ Finset.range (K * N), g q := by
    refine Finset.sum_le_sum fun q _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_bestRate_le _ _ _ _) (abs_nonneg _)
  have h2 : ∀ N : ℕ, ∑ q ∈ Finset.range (K * N), g q = N * periodBound σ r := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have : ∑ q ∈ Finset.range K, g (K * N + q) = periodBound σ r := by
        unfold periodBound
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have : Fin.ofNat K (K * N + k.val) = k := by
          rw [ofNat_period]; apply Fin.ext; simp [Fin.val_ofNat, Nat.mod_eq_of_lt k.isLt]
        simp only [g, this]
      rw [this]; push_cast; ring
  exact h1.trans_eq (h2 N)

/-- The supremum in `cycleMean` is over a nonempty set that is bounded above. -/
theorem cycleMean_set [Nonempty n] {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) :
    let S := {x | ∃ (N : ℕ) (p : ℕ → n), 0 < N ∧ IsClosedItinerary L N p ∧ x = itineraryWeight σ r L N p / N}
    S.Nonempty ∧ BddAbove S := by
  intro S
  constructor
  · obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨_, 1, fun _ => i, one_pos, ⟨rfl, fun _ _ => Relation.ReflTransGen.refl⟩, rfl⟩
  · refine ⟨periodBound σ r, ?_⟩
    rintro x ⟨N, p, hN, -, rfl⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN', mul_comm]
    exact itineraryWeight_le σ r L N p

theorem closed_weight_le [Nonempty n] {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) {N : ℕ} {p : ℕ → n} (hN : 0 < N) (h : IsClosedItinerary L N p) :
    itineraryWeight σ r L N p ≤ N * cycleMean σ r L := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : itineraryWeight σ r L N p / N ≤ cycleMean σ r L :=
    le_csSup (cycleMean_set σ r L).2 ⟨N, p, hN, h, rfl⟩
  rwa [div_le_iff₀ hN', mul_comm] at this

/-- Every itinerary along migration routes, closed or not, has weight at most `N μ` plus a constant. -/
theorem path_weight_le [Nonempty n] {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) (N : ℕ) :
    ∀ p : ℕ → n, (∀ q < K * N, Reach (L (Fin.ofNat K q)) (p q) (p (q + 1))) →
      itineraryWeight σ r L N p
        ≤ N * cycleMean σ r L + Fintype.card n * (periodBound σ r + |cycleMean σ r L|) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hp
    set μ := cycleMean σ r L with hμ
    set B := periodBound σ r with hB
    have hB0 : 0 ≤ B := periodBound_nonneg σ r
    by_cases hN : N < Fintype.card n
    · have h1 := itineraryWeight_le σ r L N p
      have h2 : (N : ℝ) ≤ Fintype.card n := by exact_mod_cast hN.le
      have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg hB0 (abs_nonneg μ))
      have h4 := mul_le_mul_of_nonneg_left (neg_le_abs μ) (Nat.cast_nonneg (α := ℝ) N)
      nlinarith
    · push Not at hN
      obtain ⟨s, t, hst, htN, heq⟩ : ∃ s t : ℕ, s < t ∧ t ≤ N ∧ p (K * s) = p (K * t) := by
        obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun t : Fin (Fintype.card n + 1) => p (K * t.val)) (by simp)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
        · exact ⟨x, y, h, le_trans (Nat.le_of_lt_succ y.isLt) hN, hf⟩
        · exact ⟨y, x, h, le_trans (Nat.le_of_lt_succ x.isLt) hN, hf.symm⟩
      obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
      obtain ⟨e, rfl⟩ : ∃ e, N = s + d + e := ⟨N - (s + d), by omega⟩
      have hd : 0 < d := by omega
      have hKt : K * (s + d) = K * s + K * d := Nat.mul_add _ _ _
      have hlen : K * (s + d + e) = K * s + K * d + K * e := by rw [Nat.mul_add, hKt]
      rw [hKt] at heq
      set c : ℕ → n := fun q => p (K * s + q) with hc
      set p' : ℕ → n := fun q => if q < K * s then p q else p (K * d + q) with hp'
      have hcyc : IsClosedItinerary L d c := by
        refine ⟨by simpa [hc] using heq.symm, fun q hq => ?_⟩
        have := hp (K * s + q) (by omega)
        rwa [ofNat_period] at this
      have hlt : ∀ q < K * s, p' q = p q ∧ p' (q + 1) = p (q + 1) := by
        intro q hq
        refine ⟨if_pos hq, ?_⟩
        by_cases h : q + 1 < K * s
        · exact if_pos h
        · have h' : q + 1 = K * s := by omega
          rw [h']
          simp only [hp', if_neg (lt_irrefl (K * s))]
          rw [Nat.add_comm (K * d), ← heq]
      have hge : ∀ q, p' (K * s + q) = p (K * s + K * d + q) ∧
          p' (K * s + q + 1) = p (K * s + K * d + q + 1) := by
        intro q
        constructor
        · simp only [hp', if_neg (show ¬ K * s + q < K * s by omega)]
          congr 1; omega
        · simp only [hp', if_neg (show ¬ K * s + q + 1 < K * s by omega)]
          congr 1; omega
      have hseason : ∀ q, Fin.ofNat K (K * s + K * d + q) = Fin.ofNat K (K * s + q) := by
        intro q
        rw [show K * s + K * d + q = K * d + (K * s + q) by omega, ofNat_period]
      have hpath : ∀ q < K * (s + e), Reach (L (Fin.ofNat K q)) (p' q) (p' (q + 1)) := by
        intro q hq
        rw [Nat.mul_add] at hq
        by_cases h : q < K * s
        · rw [(hlt q h).1, (hlt q h).2]
          exact hp q (by omega)
        · obtain ⟨u, rfl⟩ : ∃ u, q = K * s + u := ⟨q - K * s, by omega⟩
          rw [(hge u).1, (hge u).2, ← hseason]
          exact hp _ (by omega)
      have hsplit : itineraryWeight σ r L (s + d + e) p
          = itineraryWeight σ r L d c + itineraryWeight σ r L (s + e) p' := by
        unfold itineraryWeight
        rw [hlen, Nat.mul_add K s e, Finset.sum_range_add, Finset.sum_range_add,
          Finset.sum_range_add]
        have e1 : ∑ q ∈ Finset.range (K * s),
            σ (Fin.ofNat K q) * bestRate (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) (p' (q + 1)) (p' q)
            = ∑ q ∈ Finset.range (K * s),
              σ (Fin.ofNat K q) * bestRate (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) (p (q + 1)) (p q) :=
          Finset.sum_congr rfl fun q hq => by
            rw [(hlt q (Finset.mem_range.mp hq)).1, (hlt q (Finset.mem_range.mp hq)).2]
        have e2 : ∑ q ∈ Finset.range (K * d),
            σ (Fin.ofNat K (K * s + q)) * bestRate (r (Fin.ofNat K (K * s + q)))
              (L (Fin.ofNat K (K * s + q))) (p (K * s + q + 1)) (p (K * s + q))
            = ∑ q ∈ Finset.range (K * d),
              σ (Fin.ofNat K q) * bestRate (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) (c (q + 1)) (c q) :=
          Finset.sum_congr rfl fun q _ => by rw [ofNat_period]; rfl
        have e3 : ∑ q ∈ Finset.range (K * e),
            σ (Fin.ofNat K (K * s + q)) * bestRate (r (Fin.ofNat K (K * s + q)))
              (L (Fin.ofNat K (K * s + q))) (p' (K * s + q + 1)) (p' (K * s + q))
            = ∑ q ∈ Finset.range (K * e),
              σ (Fin.ofNat K (K * s + K * d + q)) * bestRate (r (Fin.ofNat K (K * s + K * d + q)))
              (L (Fin.ofNat K (K * s + K * d + q))) (p (K * s + K * d + q + 1))
                (p (K * s + K * d + q)) :=
          Finset.sum_congr rfl fun q _ => by rw [(hge q).1, (hge q).2, hseason]
        rw [e1, e2, e3]; ring
      have h1 := closed_weight_le σ r L hd hcyc
      have h2 := ih (s + e) (by omega) p' hpath
      rw [← hμ] at h1
      rw [hsplit]
      push_cast at h2 ⊢
      linarith

/-! ### Products of season matrices -/

/-- The product `F (M - 1) * ⋯ * F 0`. -/
def stepProd (F : ℕ → Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | M + 1 => F M * stepProd F M

theorem stepProd_eq (F : ℕ → Matrix n n ℝ) (M : ℕ) :
    stepProd F M = (List.ofFn fun k : Fin M => F k.val).reverse.prod := by
  induction M with
  | zero => simp [stepProd]
  | succ M ih =>
    rw [List.ofFn_succ_last]
    simp [stepProd, ih]

theorem stepProd_add (F : ℕ → Matrix n n ℝ) (M M' : ℕ) :
    stepProd F (M + M') = stepProd (fun q => F (M + q)) M' * stepProd F M := by
  induction M' with
  | zero => simp [stepProd]
  | succ M' ih =>
    rw [← Nat.add_assoc]
    simp [stepProd, ih, Matrix.mul_assoc]

theorem stepProd_period (F : ℕ → Matrix n n ℝ) (K : ℕ) (hF : ∀ N q, F (K * N + q) = F q) (N : ℕ) :
    stepProd F (K * N) = stepProd F K ^ N := by
  induction N with
  | zero => simp [stepProd]
  | succ N ih =>
    rw [Nat.mul_succ, stepProd_add, ih, pow_succ']
    simp only [hF]

theorem stepProd_stochastic (S : ℕ → Matrix n n ℝ) (h0 : ∀ q j i, 0 ≤ S q j i)
    (h1 : ∀ q i, ∑ j, S q j i = 1) (M : ℕ) :
    (∀ j i, 0 ≤ stepProd S M j i) ∧ ∀ i, ∑ j, stepProd S M j i = 1 := by
  induction M with
  | zero =>
    constructor
    · intro j i; simp only [stepProd, Matrix.one_apply]; split_ifs <;> norm_num
    · intro i; simp [stepProd, Matrix.one_apply]
  | succ M ih =>
    constructor
    · intro j i
      simp only [stepProd, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (h0 _ _ _) (ih.1 _ _)
    · intro i
      simp only [stepProd, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1, ih.2]

/-- Entrywise bound for the product along itineraries: if every itinerary from `i` to `j` has weight at most
`C`, then the `(j, i)` entry is at most `exp (T C)` times the stochastic product. -/
theorem stepProd_le {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k)
    (r : Fin K → n → ℝ) (L : Fin K → Matrix n n ℝ) (hL : ∀ k, IsMetzler (L k)) {m T : ℝ}
    (hm : 0 < m) (hT : 0 < T) (i : n) (M : ℕ) :
    ∀ (j : n) (C : ℝ),
      (∀ p : ℕ → n, p 0 = i → p M = j →
        (∀ q < M, Reach (L (Fin.ofNat K q)) (p q) (p (q + 1))) →
        ∑ q ∈ Finset.range M, σ (Fin.ofNat K q) *
          bestRate (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) (p (q + 1)) (p q) ≤ C) →
      stepProd (fun q => seasonExp (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) m
          (σ (Fin.ofNat K q) * T)) M j i
        ≤ Real.exp (T * C) * stepProd (fun q =>
          NormedSpace.exp ((σ (Fin.ofNat K q) * T * m) • L (Fin.ofNat K q))) M j i := by
  have hS : ∀ q, IsMetzler ((σ (Fin.ofNat K q) * T * m) • L (Fin.ofNat K q)) := fun q a b h => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hσ _).le hT.le) hm.le) (hL _ a b h)
  have hSst : ∀ M, ∀ j i : n, 0 ≤ stepProd (fun q =>
      NormedSpace.exp ((σ (Fin.ofNat K q) * T * m) • L (Fin.ofNat K q))) M j i := by
    intro M
    induction M with
    | zero => intro j i; simp only [stepProd, Matrix.one_apply]; split_ifs <;> norm_num
    | succ M ih =>
      intro j i
      simp only [stepProd, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (exp_nonneg_of_metzler (hS M) _ _) (ih _ _)
  induction M with
  | zero =>
    intro j C h
    simp only [stepProd, Matrix.one_apply]
    split_ifs with hji
    · have hC : 0 ≤ C := by simpa using h (fun _ => i) rfl hji.symm (by simp)
      simpa using Real.one_le_exp (mul_nonneg hT.le hC)
    · simp
  | succ M ih =>
    intro j C h
    simp only [stepProd, Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hσT : 0 ≤ σ (Fin.ofNat K M) * T := mul_nonneg (hσ _).le hT.le
    by_cases hlj : Reach (L (Fin.ofNat K M)) l j
    swap
    · unfold seasonExp
      rw [exp_entry_eq_zero (hL _) _ hm hσT hlj, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (exp_nonneg_of_metzler (hS M) _ _) (hSst M _ _))
    set u := bestRate (r (Fin.ofNat K M)) (L (Fin.ofNat K M)) j l with hu
    have h1 : seasonExp (r (Fin.ofNat K M)) (L (Fin.ofNat K M)) m (σ (Fin.ofNat K M) * T) j l
        ≤ Real.exp (σ (Fin.ofNat K M) * T * u)
          * NormedSpace.exp ((σ (Fin.ofNat K M) * T * m) • L (Fin.ofNat K M)) j l :=
      exp_entry_le (hL _) _ hm hσT (fun x hx hx' =>
        le_csSup (Set.toFinite _).bddAbove ⟨x, ⟨hx, hx'⟩, rfl⟩)
    have h2 := ih l (C - σ (Fin.ofNat K M) * u) (fun p h0 hM hp => by
      set p' : ℕ → n := fun q => if q ≤ M then p q else j with hp'
      have e1 : ∀ q ≤ M, p' q = p q := fun q hq => if_pos hq
      have e2 : p' (M + 1) = j := if_neg (by omega)
      have h3 := h p' (by rw [e1 0 (Nat.zero_le _), h0]) e2 (fun q hq => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · rw [e1 q hq'.le, e1 (q + 1) hq']
          exact hp q hq'
        · rw [e1 q le_rfl, e2, hM]
          exact hlj)
      rw [Finset.sum_range_succ, e1 M le_rfl, e2, hM] at h3
      have e3 : ∑ q ∈ Finset.range M, σ (Fin.ofNat K q) *
          bestRate (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) (p' (q + 1)) (p' q)
          = ∑ q ∈ Finset.range M, σ (Fin.ofNat K q) *
          bestRate (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) (p (q + 1)) (p q) :=
        Finset.sum_congr rfl fun q hq => by
          have hq' := Finset.mem_range.mp hq
          rw [e1 q hq'.le, e1 (q + 1) hq']
      rw [e3, ← hu] at h3
      linarith)
    have hF0 : 0 ≤ stepProd (fun q => seasonExp (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) m
          (σ (Fin.ofNat K q) * T)) M l i := by
      have : ∀ M, ∀ j i : n, 0 ≤ stepProd (fun q => seasonExp (r (Fin.ofNat K q))
          (L (Fin.ofNat K q)) m (σ (Fin.ofNat K q) * T)) M j i := by
        intro M
        induction M with
        | zero => intro j i; simp only [stepProd, Matrix.one_apply]; split_ifs <;> norm_num
        | succ M ih =>
          intro j i
          simp only [stepProd, Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (exp_nonneg_of_metzler
            (season_metzler (hL _) _ hm (mul_nonneg (hσ _).le hT.le)) _ _) (ih _ _)
      exact this M l i
    refine (mul_le_mul h1 h2 hF0 (mul_nonneg (Real.exp_pos _).le
      (exp_nonneg_of_metzler (hS M) _ _))).trans_eq ?_
    have : Real.exp (T * C) = Real.exp (σ (Fin.ofNat K M) * T * u)
        * Real.exp (T * (C - σ (Fin.ofNat K M) * u)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring

/-! ### Spectral radius -/

/-- The spectral radius of a real matrix is the modulus of one of its complex eigenvalues. -/
theorem exists_rho_eq [Nonempty n] (A : Matrix n n ℝ) :
    ∃ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), rho A = ‖z‖ := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := n) (R := ℂ) (α := ℂ)
  obtain ⟨z, hz, h⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty (A.map (algebraMap ℝ ℂ)))
  refine ⟨z, hz, ?_⟩
  unfold rho
  rw [← h]
  simp

/-- If all entries of `A ^ N` are at most `c` in absolute value, then `‖z‖ ^ N ≤ card n * c` for every
eigenvalue `z`. -/
theorem eigen_pow_le (A : Matrix n n ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)))
    (N : ℕ) {c : ℝ} (hc : ∀ j i, |(A ^ N) j i| ≤ c) : ‖z‖ ^ N ≤ Fintype.card n * c := by
  set B := A.map (algebraMap ℝ ℂ) with hB
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have h1 := hv.pow_apply N
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply] at h1
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv.2
  have : Nonempty n := ⟨x⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hvj : 0 < ‖v j‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx) (hj x (Finset.mem_univ _))
  have hBN : B ^ N = (A ^ N).map (algebraMap ℝ ℂ) :=
    (map_pow (RingHom.mapMatrix (algebraMap ℝ ℂ)) A N).symm
  have h2 : ‖z‖ ^ N * ‖v j‖ ≤ (Fintype.card n * c) * ‖v j‖ := by
    have h3 := congrFun h1 j
    rw [Pi.smul_apply, smul_eq_mul] at h3
    rw [← norm_pow, ← norm_mul, ← h3, hBN]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖(A ^ N).map (algebraMap ℝ ℂ) j i * v i‖ ≤ c * ‖v j‖ := by
      intro i _
      rw [norm_mul, Matrix.map_apply, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hc j i) (hj i (Finset.mem_univ _)) (norm_nonneg _)
        ((abs_nonneg _).trans (hc j i))
    refine (Finset.sum_le_sum this).trans_eq ?_
    simp [mul_assoc]
  exact le_of_mul_le_mul_right h2 hvj

theorem monodromy_isUnit {K : ℕ} (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) (m T : ℝ) : IsUnit (monodromy σ r L m T) := by
  unfold monodromy
  refine List.prod_isUnit fun A hA => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hA
  obtain ⟨k, rfl⟩ := hA
  exact Matrix.isUnit_exp _

/-- The spectral radius of the monodromy matrix is positive, so the logarithm in `growthRate` is genuine. -/
theorem rho_monodromy_pos [Nonempty n] {K : ℕ} (σ : Fin K → ℝ) (r : Fin K → n → ℝ)
    (L : Fin K → Matrix n n ℝ) (m T : ℝ) : 0 < rho (monodromy σ r L m T) := by
  obtain ⟨z, hz, h⟩ := exists_rho_eq (monodromy σ r L m T)
  rw [h, norm_pos_iff]
  rintro rfl
  exact spectrum.zero_notMem ℂ
    ((monodromy_isUnit σ r L m T).map (RingHom.mapMatrix (algebraMap ℝ ℂ))) hz

/-! ### Theorem A -/

/-- Theorem A: `Λ(m, T) ≤ μ(U)` for all `m > 0` and `T > 0`. -/
theorem growthRate_le_cycleMean [Nonempty n] {K : ℕ} [NeZero K] (σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k)
    (r : Fin K → n → ℝ) (L : Fin K → Matrix n n ℝ) (hL : ∀ k, IsMetzler (L k))
    (hcol : ∀ k i, ∑ j, L k j i = 0) {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    growthRate σ r L m T ≤ cycleMean σ r L := by
  set μ := cycleMean σ r L with hμ
  set c0 : ℝ := Fintype.card n * (periodBound σ r + |μ|) with hc0
  set F : ℕ → Matrix n n ℝ := fun q => seasonExp (r (Fin.ofNat K q)) (L (Fin.ofNat K q)) m
    (σ (Fin.ofNat K q) * T) with hF
  set S : ℕ → Matrix n n ℝ := fun q =>
    NormedSpace.exp ((σ (Fin.ofNat K q) * T * m) • L (Fin.ofNat K q)) with hS
  have hSm : ∀ q, IsMetzler ((σ (Fin.ofNat K q) * T * m) • L (Fin.ofNat K q)) := fun q a b h => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hσ _).le hT.le) hm.le) (hL _ a b h)
  have hSst := stepProd_stochastic S (fun q => exp_nonneg_of_metzler (hSm q))
    (fun q => exp_col_sum (fun i => by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hcol, mul_zero]))
  have hmono : monodromy σ r L m T = stepProd F K := by
    rw [stepProd_eq]
    unfold monodromy
    congr 3
    funext k
    have : Fin.ofNat K k.val = k := by
      apply Fin.ext; simp [Fin.val_ofNat, Nat.mod_eq_of_lt k.isLt]
    simp only [hF, this]
  have hpow : ∀ N, monodromy σ r L m T ^ N = stepProd F (K * N) := by
    intro N
    rw [hmono, stepProd_period F K (fun N q => by simp only [hF, ofNat_period])]
  have hentry : ∀ (N : ℕ) (j i : n), |(monodromy σ r L m T ^ N) j i| ≤ Real.exp (T * (N * μ + c0)) := by
    intro N j i
    have h1 := stepProd_le σ hσ r L hL hm hT i (K * N) j (N * μ + c0)
      (fun p _ _ hp => path_weight_le σ r L N p hp)
    have h0 : 0 ≤ stepProd F (K * N) j i := by
      have : ∀ M, ∀ j i : n, 0 ≤ stepProd F M j i := by
        intro M
        induction M with
        | zero => intro j i; simp only [stepProd, Matrix.one_apply]; split_ifs <;> norm_num
        | succ M ih =>
          intro j i
          simp only [stepProd, Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (exp_nonneg_of_metzler
            (season_metzler (hL _) _ hm (mul_nonneg (hσ _).le hT.le)) _ _) (ih _ _)
      exact this _ _ _
    have h2 : stepProd S (K * N) j i ≤ 1 :=
      (Finset.single_le_sum (f := fun j => stepProd S (K * N) j i)
        (fun j _ => (hSst _).1 j i) (Finset.mem_univ j)).trans_eq ((hSst _).2 i)
    rw [hpow, abs_of_nonneg h0]
    exact h1.trans (mul_le_of_le_one_right (Real.exp_pos _).le h2)
  obtain ⟨z, hz, hrho⟩ := exists_rho_eq (monodromy σ r L m T)
  have hpos := rho_monodromy_pos σ r L m T
  unfold growthRate
  rw [div_le_iff₀ hT]
  by_contra hcon
  push Not at hcon
  set δ := Real.log (rho (monodromy σ r L m T)) - μ * T with hδ
  have hδ0 : 0 < δ := by linarith
  have hcard : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have key : ∀ N : ℕ, (N : ℝ) * δ ≤ Real.log (Fintype.card n) + T * c0 := by
    intro N
    have h1 := eigen_pow_le _ hz N (hentry N)
    rw [← hrho] at h1
    have h2 := Real.log_le_log (pow_pos hpos N) h1
    rw [Real.log_pow, Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [hδ]; linear_combination h2
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log (Fintype.card n) + T * c0) / δ)
  rw [div_lt_iff₀ hδ0] at hN
  exact absurd (key N) (not_le.mpr hN)

/-! ### System (38) -/

/-- System (38): in season `k` patch `k` has rate `a` and is isolated; the others have rate `b`. -/
def r38 (a b : ℝ) (k l : Fin 3) : ℝ := if l = k then a else b

/-- System (38): in season `k` the two patches other than `k` exchange individuals at unit rate. -/
def L38 (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i => if i = k ∨ j = k then 0 else if i = j then -1 else 1

theorem L38_metzler (k : Fin 3) : IsMetzler (L38 k) := by
  intro j i h
  simp only [L38, Matrix.of_apply, if_neg h.symm]
  split_ifs <;> norm_num

theorem L38_colsum (k i : Fin 3) : ∑ j, L38 k j i = 0 := by
  fin_cases k <;> fin_cases i <;> simp [L38, Fin.sum_univ_three]

theorem L38_edge {k i j : Fin 3} (hij : i ≠ j) : 0 < L38 k j i ↔ i ≠ k ∧ j ≠ k := by
  simp only [L38, Matrix.of_apply, if_neg hij]
  split_ifs with h
  · simp only [lt_self_iff_false, false_iff]; tauto
  · simp only [zero_lt_one, true_iff]; tauto

theorem L38_reach {k i j : Fin 3} (h : Reach (L38 k) i j) : (i = k ↔ j = k) := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    have := (L38_edge hbc.1).mp hbc.2
    tauto

theorem L38_reach_of_ne {k i j : Fin 3} (hi : i ≠ k) (hj : j ≠ k) : Reach (L38 k) i j := by
  by_cases h : i = j
  · subst h; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨h, (L38_edge h).mpr ⟨hi, hj⟩⟩

theorem bestRate_38 (a b : ℝ) {k i j : Fin 3} (h : Reach (L38 k) i j) :
    bestRate (r38 a b k) (L38 k) j i = if i = k then a else b := by
  have : r38 a b k '' {l | Reach (L38 k) i l ∧ Reach (L38 k) l j} = {if i = k then a else b} := by
    apply Set.Subset.antisymm
    · rintro x ⟨l, ⟨hl, -⟩, rfl⟩
      have := L38_reach hl
      simp only [r38, Set.mem_singleton_iff, this]
    · rintro x rfl
      exact ⟨i, ⟨Relation.ReflTransGen.refl, h⟩, rfl⟩
  unfold bestRate
  rw [this, csSup_singleton]

/-- The bound of Corollary A is the cycle mean itself. -/
theorem cycleMean_38 {a b : ℝ} (hab : b ≤ a) :
    cycleMean (fun _ : Fin 3 => (1 / 3 : ℝ)) (r38 a b) L38 = (a + b) / 2 := by
  have hup : ∀ x ∈ {x | ∃ (N : ℕ) (p : ℕ → Fin 3), 0 < N ∧ IsClosedItinerary L38 N p ∧
      x = itineraryWeight (fun _ : Fin 3 => (1 / 3 : ℝ)) (r38 a b) L38 N p / N},
      x ≤ (a + b) / 2 := by
    rintro x ⟨N, p, hN, ⟨hcl, hp⟩, rfl⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have : NeZero (3 * N) := ⟨by omega⟩
    have hval : ∀ q, (Fin.ofNat 3 q).val = q % 3 := fun q => by simp [Fin.val_ofNat]
    have hiff : ∀ q, (p q = Fin.ofNat 3 q) ↔ (p q).val = q % 3 := fun q => by
      rw [Fin.ext_iff, hval]
    have hw : itineraryWeight (fun _ : Fin 3 => (1 / 3 : ℝ)) (r38 a b) L38 N p
        = 1 / 3 * ∑ q : Fin (3 * N), (if (p q.val).val = q.val % 3 then a else b) := by
      unfold itineraryWeight
      rw [← Finset.sum_range (fun q => if (p q).val = q % 3 then a else b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [bestRate_38 a b (hp q (Finset.mem_range.mp hq))]
      simp only [hiff]
    have hb := itinerary_bound (N := N) (fun q => (p q.val).val) (fun q hq => by
      have h1 := hp q.val q.isLt
      have h2 := (L38_reach h1).mp ((hiff q.val).mpr hq)
      have h3 : p (q.val + 1) = p q.val := h2.trans ((hiff q.val).mpr hq).symm
      have h4 : p (q + 1).val = p (q.val + 1) := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        rcases Nat.lt_or_ge (q.val + 1) (3 * N) with h | h
        · rw [Nat.mod_eq_of_lt h]
        · have : q.val + 1 = 3 * N := by have := q.isLt; omega
          rw [this, Nat.mod_self, hcl]
      simp only [h4, h3]) a b hab
    rw [hw, div_le_iff₀ hN']
    push_cast at hb
    linarith
  have hmem : (a + b) / 2 ∈ {x | ∃ (N : ℕ) (p : ℕ → Fin 3), 0 < N ∧ IsClosedItinerary L38 N p ∧
      x = itineraryWeight (fun _ : Fin 3 => (1 / 3 : ℝ)) (r38 a b) L38 N p / N} := by
    set p : ℕ → Fin 3 := fun q => ![0, 0, 2, 2, 1, 1] (Fin.ofNat 6 q) with hp
    have hreach : ∀ q < 3 * 2, Reach (L38 (Fin.ofNat 3 q)) (p q) (p (q + 1)) := by
      intro q hq
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact L38_reach_of_ne (by decide) (by decide)
      · exact Relation.ReflTransGen.refl
      · exact L38_reach_of_ne (by decide) (by decide)
      · exact Relation.ReflTransGen.refl
      · exact L38_reach_of_ne (by decide) (by decide)
    refine ⟨2, p, two_pos, ⟨rfl, hreach⟩, ?_⟩
    unfold itineraryWeight
    rw [Finset.sum_congr rfl (fun q hq => by
      rw [bestRate_38 a b (hreach q (Finset.mem_range.mp hq))])]
    have h0 : p 0 = Fin.ofNat 3 0 := by decide
    have h1 : p 1 ≠ Fin.ofNat 3 1 := by change (0 : Fin 3) ≠ 1; decide
    have h2 : p 2 = Fin.ofNat 3 2 := by change (2 : Fin 3) = 2; rfl
    have h3 : p 3 ≠ Fin.ofNat 3 3 := by change (2 : Fin 3) ≠ 0; decide
    have h4 : p 4 = Fin.ofNat 3 4 := by change (1 : Fin 3) = 1; rfl
    have h5 : p 5 ≠ Fin.ofNat 3 5 := by change (1 : Fin 3) ≠ 2; decide
    simp only [show 3 * 2 = 6 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
      if_pos h0, if_neg h1, if_pos h2, if_neg h3, if_pos h4, if_neg h5]
    push_cast; ring
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

/-- Corollary A: `Λ(m, T) ≤ (a + b) / 2` for system (38), all `m > 0`, `T > 0`. -/
theorem growthRate_38_le {a b : ℝ} (hab : b ≤ a) {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    growthRate (fun _ : Fin 3 => (1 / 3 : ℝ)) (r38 a b) L38 m T ≤ (a + b) / 2 :=
  (growthRate_le_cycleMean _ (fun _ => by norm_num) _ _ L38_metzler L38_colsum hm hT).trans_eq
    (cycleMean_38 hab)

/-! ### Non-vacuity -/

/-- The data of system (38) meet all hypotheses of Theorem A. -/
example : (∀ _k : Fin 3, (0 : ℝ) < 1 / 3) ∧ (∀ k, IsMetzler (L38 k)) ∧
    (∀ k i, ∑ j, L38 k j i = 0) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  ⟨fun _ => by norm_num, L38_metzler, L38_colsum, one_pos, one_pos⟩

/-- The bound is a genuine finite value, strictly below the largest rate when `b < a`. -/
example : cycleMean (fun _ : Fin 3 => (1 / 3 : ℝ)) (r38 1 (-1)) L38 = 0 ∧ (0 : ℝ) < 1 :=
  ⟨by rw [cycleMean_38 (by norm_num)]; norm_num, one_pos⟩

end DispersalGrowth
