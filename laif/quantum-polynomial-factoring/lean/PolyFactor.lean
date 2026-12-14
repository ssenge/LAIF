import Mathlib

/-!
# Quantum factoring over finite fields below exponent 4/3 under a divisor hypothesis

The algorithm first extracts every irreducible factor of degree at most `t` classically, at cost
`n · t^γ` (up to `n^{o(1)}` factors, collected in a function `lam`), and then runs quantum order finding of the
Frobenius map on the rest, with `ℓ = (n / t) (log₂ n + 1) + 1` bits of precision. A polynomial whose irreducible
factors all have degree greater than `t` is modelled by the list of its factor degrees.

* `length_mul_succ_le`, `length_mul_le`: a list of degrees, each greater than `t`, with sum at most `n`, has at most
  `n / t` entries.
* `dvd_lcmList`, `lcmList_le_pow`, `lcmList_lt_two_pow`: the least common multiple of the degrees (the order of the
  Frobenius map) is at most `n ^ r` and below `2 ^ ℓ`, so `ℓ` bits suffice for order finding.
* `algCost_le`: the cost of the algorithm, given the cost of small-degree extraction, of order finding and of the
  factorization of the order as named hypotheses, and the recursion as a list of levels of disjoint nodes.
* `balance_left`, `balance_right`: with `t = n ^ (1 / (1 + γ))` both terms equal `n ^ (1 + γ / (1 + γ))`.
* `exponent_lt_four_thirds`, `exponent_half`, `exponent_third`, `exponent_three_eighths`: the exponent is below
  `4/3` exactly when `γ < 1/2`; the values `4/3`, `5/4` and `14/11`.
* `DivisorCover`, `divisorCover_factorial`, `not_divisorCover_same`: the covering condition of the divisor
  hypothesis with nonzero differences; it holds for `S = {t! + 1}`, `T = {1}`, and fails for `S = T = {1}`.
* `hyps_hold`, `cost_bound_nontrivial`: the cost hypotheses are satisfiable, and the final bound `n ^ (5/4)` is
  below `n ^ (4/3)` for `n > 1`.
-/

namespace PolyFactor

/-! ## Number of factors and the order of the Frobenius map -/

theorem length_mul_succ_le (t : ℕ) :
    ∀ ds : List ℕ, (∀ d ∈ ds, t < d) → ds.length * (t + 1) ≤ ds.sum
  | [], _ => by simp
  | d :: ds, h => by
    have ih := length_mul_succ_le t ds (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hd : t < d := h d (by simp)
    simp only [List.length_cons, List.sum_cons]
    nlinarith

/-- A list of degrees, each greater than `t`, with sum at most `n`, has at most `n / t` entries. -/
theorem length_mul_le {t n : ℕ} {ds : List ℕ} (h : ∀ d ∈ ds, t < d) (hs : ds.sum ≤ n) :
    ds.length * t ≤ n := by
  have := length_mul_succ_le t ds h
  nlinarith

theorem length_le_div {t n : ℕ} (ht : 0 < t) {ds : List ℕ} (h : ∀ d ∈ ds, t < d) (hs : ds.sum ≤ n) :
    ds.length ≤ n / t :=
  (Nat.le_div_iff_mul_le ht).mpr (length_mul_le h hs)

/-- Least common multiple of a list of degrees. -/
def lcmList : List ℕ → ℕ
  | [] => 1
  | d :: ds => Nat.lcm d (lcmList ds)

theorem dvd_lcmList : ∀ {ds : List ℕ} {d : ℕ}, d ∈ ds → d ∣ lcmList ds
  | [], _, h => by simp at h
  | e :: ds, d, h => by
    simp only [lcmList]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.dvd_lcm_left _ _
    · exact (dvd_lcmList h').trans (Nat.dvd_lcm_right _ _)

theorem lcmList_dvd_prod : ∀ ds : List ℕ, lcmList ds ∣ ds.prod
  | [] => by simp [lcmList]
  | d :: ds => by
    simp only [lcmList, List.prod_cons]
    exact Nat.lcm_dvd (dvd_mul_right d _) (dvd_mul_of_dvd_right (lcmList_dvd_prod ds) d)

theorem prod_le_pow {n : ℕ} : ∀ ds : List ℕ, (∀ d ∈ ds, d ≤ n) → ds.prod ≤ n ^ ds.length
  | [], _ => by simp
  | d :: ds, h => by
    have ih := prod_le_pow ds (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hd : d ≤ n := h d (by simp)
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul hd ih

theorem prod_pos : ∀ ds : List ℕ, (∀ d ∈ ds, 0 < d) → 0 < ds.prod
  | [], _ => by simp
  | d :: ds, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h d (by simp)) (prod_pos ds (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- The order of the Frobenius map (the least common multiple of the degrees) is at most `n ^ r`. -/
theorem lcmList_le_pow {t n : ℕ} {ds : List ℕ} (h : ∀ d ∈ ds, t < d) (hs : ds.sum ≤ n) :
    lcmList ds ≤ n ^ ds.length := by
  have hle : ∀ d ∈ ds, d ≤ n := fun d hd =>
    (List.le_sum_of_mem hd).trans hs
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => lt_of_le_of_lt (Nat.zero_le t) (h d hd)
  exact (Nat.le_of_dvd (prod_pos ds hpos) (lcmList_dvd_prod ds)).trans (prod_le_pow ds hle)

/-- Bits of precision for order finding. -/
def ell (n t : ℕ) : ℕ := n / t * (Nat.log 2 n + 1) + 1

/-- `ℓ = (n / t) (log₂ n + 1) + 1` bits suffice: the order is below `2 ^ ℓ`. -/
theorem lcmList_lt_two_pow {t n : ℕ} (ht : 0 < t) {ds : List ℕ} (h : ∀ d ∈ ds, t < d)
    (hs : ds.sum ≤ n) : lcmList ds < 2 ^ ell n t := by
  have h1 := lcmList_le_pow h hs
  have hr := length_le_div ht h hs
  have hn : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n ^ ds.length ≤ 2 ^ ((Nat.log 2 n + 1) * ds.length) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hn.le _
  have h3 : (Nat.log 2 n + 1) * ds.length ≤ n / t * (Nat.log 2 n + 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hr
  have h4 : 2 ^ ((Nat.log 2 n + 1) * ds.length) < 2 ^ ell n t :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold ell; omega)
  omega

/-! ## Cost model -/

/-- Small-degree extraction with exponent `γ`: given a squarefree polynomial of degree `n` and `t ≤ n`, the
classical algorithm returns the factor containing all irreducible factors of degree at most `t`, with its
distinct-degree factorization, at cost at most `C · lam n · n · t ^ γ`. For `γ = 1/2` this is the baby-step
giant-step algorithm with fast modular composition (Kedlaya and Umans, SIAM J. Comput. 40(6), 2011); under the
Strong `(α, β)`-Divisor Conjecture it holds with `γ = max α β` by Lemma 4.2, Lemma 4.3, Theorem 2.1 and
Theorem 4.8 of Umans and Wang, arXiv:2511.10851. -/
def ExtractionBound (γ C : ℝ) (lam : ℕ → ℝ) (ext : ℕ → ℕ → ℝ) : Prop :=
  ∀ n t : ℕ, 1 ≤ t → t ≤ n → ext n t ≤ C * lam n * n * (t : ℝ) ^ γ

/-- Quantum order finding of a power of the Frobenius map modulo a polynomial of degree `m ≤ n`, with `ℓ` bits:
cost at most `C · lam n · ℓ · m` (Doliskani, arXiv:1807.09675, Algorithm 1 and its analysis, together with the
power sequence of Proposition 8). -/
def OrderFindingBound (C : ℝ) (lam : ℕ → ℝ) (ordf : ℕ → ℕ → ℝ) : Prop :=
  ∀ n ℓ m : ℕ, m ≤ n → ordf ℓ m ≤ C * lam n * ℓ * m

/-- Factorization of the order, which is `n`-smooth, at one node: cost at most `C · lam n · n`
(Doliskani, arXiv:1807.09675, Proposition 9). -/
def FactorBound (C : ℝ) (lam : ℕ → ℝ) (fac : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, fac n ≤ C * lam n * n

/-- A level of the recursion: disjoint nodes, each a nonempty list of factor degrees greater than `t`, of total
degree at most `n`. -/
def ValidLevel (n t : ℕ) (lv : List (List ℕ)) : Prop :=
  (∀ node ∈ lv, node ≠ [] ∧ ∀ d ∈ node, t < d) ∧ lv.flatten.sum ≤ n

/-- Cost of one node of degree `node.sum`: order finding with `ℓ` bits and the factorization of the order. -/
def nodeCost (ordf : ℕ → ℕ → ℝ) (fac : ℕ → ℝ) (n t : ℕ) (node : List ℕ) : ℝ :=
  ordf (ell n t) node.sum + fac n

/-- Cost of the algorithm: extraction, then the levels of the recursion. -/
def algCost (ext : ℕ → ℕ → ℝ) (ordf : ℕ → ℕ → ℝ) (fac : ℕ → ℝ) (n t : ℕ)
    (levels : List (List (List ℕ))) : ℝ :=
  ext n t + (levels.map fun lv => (lv.map (nodeCost ordf fac n t)).sum).sum

theorem sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sum_map_const {α : Type*} (l : List α) (c : ℝ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

theorem sum_map_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_sum_cast (lv : List (List ℕ)) :
    (lv.map fun node => (node.sum : ℝ)).sum = (lv.flatten.sum : ℝ) := by
  induction lv with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, ih]; push_cast; ring

/-- One valid level has at most `n / t` nodes. -/
theorem level_length_le {n t : ℕ} (ht : 0 < t) {lv : List (List ℕ)} (h : ValidLevel n t lv) :
    lv.length ≤ n / t := by
  -- each node contributes at least one degree greater than `t`
  have key : ∀ lv : List (List ℕ), (∀ node ∈ lv, node ≠ [] ∧ ∀ d ∈ node, t < d) →
      lv.length * (t + 1) ≤ lv.flatten.sum := by
    intro lv
    induction lv with
    | nil => simp
    | cons a l ih =>
      intro hl
      have ha := hl a (by simp)
      have hrest := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hlen := length_mul_succ_le t a ha.2
      have hpos : 1 ≤ a.length := List.length_pos_iff.mpr ha.1
      simp only [List.length_cons, List.flatten_cons, List.sum_append]
      nlinarith
  have := key lv h.1
  exact (Nat.le_div_iff_mul_le ht).mpr (by nlinarith [h.2])

/-- Cost of one valid level: at most `lam n · (C_o · ℓ · n + C_f · (n / t) · n)`. -/
theorem level_cost_le {n t : ℕ} (ht : 0 < t) {Co Cf : ℝ} {lam : ℕ → ℝ} {ordf : ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : 0 ≤ lam n)
    (ho : OrderFindingBound Co lam ordf) (hf : FactorBound Cf lam fac)
    {lv : List (List ℕ)} (hv : ValidLevel n t lv) :
    (lv.map (nodeCost ordf fac n t)).sum ≤
      Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n := by
  have hnode : ∀ node ∈ lv, nodeCost ordf fac n t node ≤
      Co * lam n * ell n t * node.sum + Cf * lam n * n := by
    intro node hnd
    have hsub : node.sum ≤ n := by
      have : node.sum ≤ lv.flatten.sum := by
        rw [List.sum_flatten]; exact List.le_sum_of_mem (List.mem_map_of_mem hnd)
      exact this.trans hv.2
    exact add_le_add (ho n _ _ hsub) (hf n)
  refine (sum_map_le lv _ _ hnode).trans ?_
  rw [List.sum_map_add]
  have e1 : (lv.map fun node => Co * lam n * ell n t * (node.sum : ℝ)).sum =
      Co * lam n * ell n t * (lv.flatten.sum : ℝ) := by
    rw [sum_map_mul, sum_map_sum_cast]
  rw [e1, sum_map_const]
  have hflat : (lv.flatten.sum : ℝ) ≤ n := by exact_mod_cast hv.2
  have hlen : (lv.length : ℝ) ≤ ((n / t : ℕ) : ℝ) := by exact_mod_cast level_length_le ht hv
  have hc1 : 0 ≤ Co * lam n * ell n t := by positivity
  have hc2 : 0 ≤ Cf * lam n * n := by positivity
  have := mul_le_mul_of_nonneg_left hflat hc1
  have := mul_le_mul_of_nonneg_right hlen hc2
  nlinarith

/-- **Theorem 1 (cost).** With small-degree extraction of exponent `γ`, quantum order finding and the factorization
of the order as hypotheses, and a recursion of at most `D` valid levels (Doliskani, arXiv:1807.09675, Lemma 7),
the algorithm costs at most
`lam n · (C_x · n · t ^ γ + D · (C_o · ℓ · n + C_f · (n / t) · n))` with `ℓ = (n / t)(log₂ n + 1) + 1`. -/
theorem algCost_le {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBound Co lam ordf) (hf : FactorBound Cf lam fac)
    {n t D : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {levels : List (List (List ℕ))}
    (hD : levels.length ≤ D) (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    algCost ext ordf fac n t levels ≤
      Cx * lam n * n * (t : ℝ) ^ γ +
        D * (Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n) := by
  unfold algCost
  refine add_le_add (hx n t ht htn) ?_
  have hlev : ∀ lv ∈ levels, (lv.map (nodeCost ordf fac n t)).sum ≤
      Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n :=
    fun lv hl => level_cost_le (by omega) hCo hCf (hlam n) ho hf (hv lv hl)
  refine (sum_map_le levels _ _ hlev).trans ?_
  rw [sum_map_const]
  have hD' : (levels.length : ℝ) ≤ D := by exact_mod_cast hD
  have hc : 0 ≤ Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n := by
    have := hlam n; positivity
  exact mul_le_mul_of_nonneg_right hD' hc

/-! ## Balancing and exponents -/

/-- With `t = n ^ (1 / (1 + γ))`, the extraction term `n · t ^ γ` equals `n ^ (1 + γ / (1 + γ))`. -/
theorem balance_left {n γ : ℝ} (hn : 0 < n) (hγ : 0 ≤ γ) :
    n * (n ^ (1 / (1 + γ))) ^ γ = n ^ (1 + γ / (1 + γ)) := by
  rw [← Real.rpow_mul hn.le, Real.rpow_add hn, Real.rpow_one]
  congr 2
  field_simp

/-- With `t = n ^ (1 / (1 + γ))`, the order-finding term `n ^ 2 / t` equals `n ^ (1 + γ / (1 + γ))`. -/
theorem balance_right {n γ : ℝ} (hn : 0 < n) (hγ : 0 ≤ γ) :
    n ^ (2 : ℝ) / n ^ (1 / (1 + γ)) = n ^ (1 + γ / (1 + γ)) := by
  rw [← Real.rpow_sub hn]
  congr 1
  field_simp
  ring

theorem exponent_lt_four_thirds {γ : ℝ} (hγ : 0 ≤ γ) : 1 + γ / (1 + γ) < 4 / 3 ↔ γ < 1 / 2 := by
  have h : 0 < 1 + γ := by linarith
  rw [← sub_pos, ← sub_pos (a := 1 / 2)]
  have e : 4 / 3 - (1 + γ / (1 + γ)) = (1 / 2 - γ) * (2 / (3 * (1 + γ))) := by
    field_simp; ring
  rw [e]
  constructor
  · intro hp
    by_contra hc
    push_neg at hc
    have : (1 / 2 - γ) * (2 / (3 * (1 + γ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · intro hp; positivity

theorem exponent_half : (1 : ℝ) + (1 / 2) / (1 + 1 / 2) = 4 / 3 := by norm_num

theorem exponent_third : (1 : ℝ) + (1 / 3) / (1 + 1 / 3) = 5 / 4 := by norm_num

theorem exponent_three_eighths : (1 : ℝ) + (3 / 8) / (1 + 3 / 8) = 14 / 11 := by norm_num

/-! ## The covering condition of the divisor hypothesis -/

/-- Covering condition of the divisor hypothesis: every integer in `[1, t]` divides a nonzero difference
`s - s'` with `s ∈ S`, `s' ∈ T` (Umans and Wang, arXiv:2511.10851, Conjecture 3.3, with differences required
to be nonzero). -/
def DivisorCover (t : ℕ) (S T : Finset ℤ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ t → ∃ s ∈ S, ∃ s' ∈ T, s ≠ s' ∧ (d : ℤ) ∣ s - s'

/-- The covering condition holds, with one element each, for `S = {t! + 1}` and `T = {1}`. -/
theorem divisorCover_factorial (t : ℕ) :
    DivisorCover t {((t.factorial : ℕ) : ℤ) + 1} {1} := by
  intro d hd hdt
  refine ⟨_, Finset.mem_singleton_self _, 1, Finset.mem_singleton_self _, ?_, ?_⟩
  · have := Nat.factorial_pos t
    omega
  · simp only [add_sub_cancel_right]
    exact_mod_cast Nat.dvd_factorial hd hdt

/-- With equal one-element sets the covering condition fails for `t ≥ 1`: zero differences do not count. -/
theorem not_divisorCover_same {t : ℕ} (ht : 1 ≤ t) : ¬ DivisorCover t {1} {1} := by
  intro h
  obtain ⟨s, hs, s', hs', hne, -⟩ := h 1 le_rfl ht
  simp only [Finset.mem_singleton] at hs hs'
  exact hne (hs.trans hs'.symm)

/-! ## Non-vacuity -/

/-- The cost hypotheses of `algCost_le` are satisfiable, with costs equal to their bounds, for every `γ`. -/
theorem hyps_hold (γ : ℝ) :
    ExtractionBound γ 1 (fun _ => 1) (fun n t => (n : ℝ) * (t : ℝ) ^ γ) ∧
    OrderFindingBound 1 (fun _ => 1) (fun ℓ m => (ℓ : ℝ) * m) ∧
    FactorBound 1 (fun _ => 1) (fun n => (n : ℝ)) := by
  refine ⟨fun n t _ _ => by simp, fun n ℓ m _ => by simp, fun n => by simp⟩

/-- A valid level exists: one node of `n / (t + 1)` factors of degree `t + 1` (with `t + 1 ≤ n`). -/
theorem validLevel_exists {n t : ℕ} (h : t + 1 ≤ n) :
    ValidLevel n t [List.replicate (n / (t + 1)) (t + 1)] := by
  refine ⟨?_, ?_⟩
  · intro node hn
    simp only [List.mem_singleton] at hn
    subst hn
    refine ⟨?_, fun d hd => by rw [(List.eq_of_mem_replicate hd)]; omega⟩
    have : 1 ≤ n / (t + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    simp only [ne_eq, List.replicate_eq_nil_iff]; omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.sum_replicate, smul_eq_mul]
    exact Nat.div_mul_le_self n (t + 1)

/-- The final bound has content: `n ^ (5/4) < n ^ (4/3)` for `n > 1`. -/
theorem cost_bound_nontrivial {n : ℝ} (hn : 1 < n) : n ^ ((5 : ℝ) / 4) < n ^ ((4 : ℝ) / 3) :=
  Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)

end PolyFactor
