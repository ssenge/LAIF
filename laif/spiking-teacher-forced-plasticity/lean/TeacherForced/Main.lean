import Mathlib

/-!
# Local plasticity with a teacher and no error feedback

A neuron has `2 K + 2` inputs `α, β, a k, b k` (`k < K`) and has to classify `4 K` examples:

* positive: `{α, β, b k}` and `{α, a k}`,
* negative: `{α, b k}` and `{a k}`.

During training the output is forced to the label. Synapse `i` gets a weight that is an arbitrary function of the
history of its own input and the labels. The threshold is arbitrary and may depend on everything.

* `solves_example`: the task has a solution with positive weights.
* `card_good_mul_choose_le`: for real numbers on `2 K` places, at most a share `1 / C(2K, K)` of the permutations puts
  larger numbers on all places `a k` than on all places `b k`.
* `success_le`: for an exchangeable law of the training sequence and a uniform assignment of the inputs to the synapses,
  training solves the task with probability at most `1 / C(2K, K)`.
* `success_randomized_le`: the same for rules with a random seed that is independent of the training sequence.
* `success_random_order_le`, `success_random_order_all_le`: the bound for one or many passes in random order.
* `not_solves_both`: if all synapses follow one deterministic rule, training fails on one of two orders.
-/

noncomputable section

namespace TeacherForced

open Finset Equiv

/-- The inputs `a k = (true, k)` and `b k = (false, k)`. -/
abbrev J (K : ℕ) := Bool × Fin K

/-- All inputs: `α = inl false`, `β = inl true`, and the `a k`, `b k`. -/
abbrev Input (K : ℕ) := Bool ⊕ J K

/-- An example is its label together with the unique input of type `a` or `b` that is active in it. -/
abbrev Example (K : ℕ) := Bool × J K

/-- Which inputs are active: `(true, b k) = {α, β, b k}`, `(true, a k) = {α, a k}`, `(false, b k) = {α, b k}`,
`(false, a k) = {a k}`. -/
def active {K : ℕ} (e : Example K) : Input K → Bool
  | .inl false => e.1 || !e.2.1
  | .inl true => e.1 && !e.2.1
  | .inr j => decide (j = e.2)

/-- The summed weights of the active inputs. -/
def drive {K : ℕ} (w : Input K → ℝ) (e : Example K) : ℝ := ∑ i, if active e i then w i else 0

/-- Weights `w` and threshold `θ` classify all examples correctly. -/
def Solves {K : ℕ} (w : Input K → ℝ) (θ : ℝ) : Prop :=
  ∀ e : Example K, if e.1 then θ < drive w e else drive w e < θ

theorem drive_eq {K : ℕ} (w : Input K → ℝ) (e : Example K) :
    drive w e = (if active e (.inl false) then w (.inl false) else 0) +
      (if active e (.inl true) then w (.inl true) else 0) + w (.inr e.2) := by
  have h : ∑ j : J K, (if active e (.inr j) then w (.inr j) else 0) = w (.inr e.2) := by
    simp [active]
  rw [drive, Fintype.sum_sum_type, h, Fintype.sum_bool, add_comm (ite _ _ _) (ite _ _ _)]

/-- The task has a solution with positive weights. -/
theorem solves_example (K : ℕ) :
    Solves (K := K) (Sum.elim (fun _ => 1) (fun j => if j.1 then 2 else 1)) (5 / 2) := by
  rintro ⟨y, c, k⟩
  cases y <;> cases c <;> simp [drive_eq, active] <;> norm_num

/-- In every solution the weights of the `a k` are larger than those of the `b l`. -/
theorem Solves.lt {K : ℕ} {w : Input K → ℝ} {θ : ℝ} (h : Solves w θ) (k l : Fin K) :
    w (.inr (false, l)) < w (.inr (true, k)) := by
  have h1 := h (true, (true, k))
  have h2 := h (false, (false, l))
  simp [drive_eq, active] at h1 h2
  linarith

/-! ### A counting lemma -/

/-- The numbers `u` on the places `ρ (a k)` are larger than those on the places `ρ (b l)`. -/
def Good {K : ℕ} (u : J K → ℝ) (ρ : Perm (J K)) : Prop :=
  ∀ k l, u (ρ (false, l)) < u (ρ (true, k))

/-- The places of type `a`. -/
def placesA (K : ℕ) : Finset (J K) := univ.filter fun j => j.1 = true

theorem mem_placesA {K : ℕ} (j : J K) : j ∈ placesA K ↔ j.1 = true := by
  simp [placesA]

theorem card_placesA (K : ℕ) : (placesA K).card = K := by
  have h : placesA K = ({true} : Finset Bool) ×ˢ (univ : Finset (Fin K)) := by
    ext ⟨c, k⟩
    simp [placesA]
  rw [h, card_product]
  simp

/-- All good permutations map the places of type `a` onto the same set. -/
theorem Good.map_eq {K : ℕ} {u : J K → ℝ} {ρ σ : Perm (J K)} (hρ : Good u ρ) (hσ : Good u σ) :
    (placesA K).map ρ.toEmbedding = (placesA K).map σ.toEmbedding := by
  by_contra hne
  have hc : ((placesA K).map σ.toEmbedding).card = ((placesA K).map ρ.toEmbedding).card := by
    rw [card_map, card_map]
  have key : ∀ {τ : Perm (J K)} {x : J K}, x ∉ (placesA K).map τ.toEmbedding →
      ∃ l, x = τ (false, l) := by
    intro τ x hx
    rcases h : τ.symm x with ⟨c, l⟩
    have hx' : x = τ (c, l) := by rw [← h, Equiv.apply_symm_apply]
    cases c with
    | false => exact ⟨l, hx'⟩
    | true =>
      refine absurd (mem_map.2 ⟨(true, l), (mem_placesA _).2 rfl, ?_⟩) hx
      simpa using hx'.symm
  have key' : ∀ {τ : Perm (J K)} {x : J K}, x ∈ (placesA K).map τ.toEmbedding →
      ∃ k, x = τ (true, k) := by
    intro τ x hx
    obtain ⟨⟨c, k⟩, hj, hx'⟩ := mem_map.1 hx
    have hc' : c = true := (mem_placesA _).1 hj
    subst hc'
    exact ⟨k, by simpa using hx'.symm⟩
  have h1 : ¬ (placesA K).map ρ.toEmbedding ⊆ (placesA K).map σ.toEmbedding :=
    fun h => hne (eq_of_subset_of_card_le h hc.le)
  have h2 : ¬ (placesA K).map σ.toEmbedding ⊆ (placesA K).map ρ.toEmbedding :=
    fun h => hne (eq_of_subset_of_card_le h hc.ge).symm
  obtain ⟨x, hx1, hx2⟩ := not_subset.1 h1
  obtain ⟨y, hy1, hy2⟩ := not_subset.1 h2
  obtain ⟨k, rfl⟩ := key' hx1
  obtain ⟨l, hl⟩ := key hx2
  obtain ⟨n, rfl⟩ := key' hy1
  obtain ⟨m, hm⟩ := key hy2
  have h3 := hρ k m
  have h4 := hσ n l
  rw [← hm] at h3
  rw [← hl] at h4
  exact lt_asymm h3 h4

/-- For every set of `K` places some permutation maps the places of type `a` onto it. -/
theorem exists_perm {K : ℕ} (s : Finset (J K)) (hs : s.card = K) :
    ∃ κ : Perm (J K), (placesA K).map κ.toEmbedding = s := by
  have hcard : (placesA K).card = s.card := by rw [card_placesA, hs]
  let e : { x // x ∈ placesA K } ≃ { x // x ∈ s } := Finset.equivOfCardEq hcard
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [card_map, hcard])⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
  exact e.extendSubtype_mem j hj

open Classical in
/-- At most a share `1 / C(2K, K)` of the permutations is good. -/
theorem card_good_mul_choose_le {K : ℕ} (u : J K → ℝ) :
    (univ.filter (Good u)).card * (2 * K).choose K ≤ Fintype.card (Perm (J K)) := by
  rcases (univ.filter (Good u)).eq_empty_or_nonempty with h0 | ⟨σ, hσ⟩
  · simp [h0]
  have hσ' : Good u σ := (mem_filter.1 hσ).2
  have hJ : (univ : Finset (J K)).card = 2 * K := by simp
  choose κ hκ using fun s : { s : Finset (J K) // s.card = K } => exists_perm s.1 s.2
  let f : Perm (J K) × Finset (J K) → Perm (J K) := fun p =>
    if h : p.2.card = K then κ ⟨p.2, h⟩ * (σ⁻¹ * p.1) else 1
  have hmem : ∀ p ∈ (univ.filter (Good u)) ×ˢ (univ : Finset (J K)).powersetCard K,
      ∃ h : p.2.card = K, Good u p.1 ∧ f p = κ ⟨p.2, h⟩ * (σ⁻¹ * p.1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h3 := (mem_powersetCard.1 h2).2
    exact ⟨h3, (mem_filter.1 h1).2, by simp only [f, dite_eq_left h3]⟩
  have himg : ∀ p ∈ (univ.filter (Good u)) ×ˢ (univ : Finset (J K)).powersetCard K,
      (placesA K).map (f p).toEmbedding = p.2 := by
    intro p hp
    obtain ⟨h, hg, hf⟩ := hmem p hp
    have h1 : (placesA K).map (σ⁻¹ * p.1).toEmbedding = placesA K := by
      have h2 := hg.map_eq hσ'
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
        have h3 : p.1 j ∈ (placesA K).map σ.toEmbedding := by
          rw [← h2]; exact mem_map.2 ⟨j, hj, rfl⟩
        obtain ⟨i, hi, h4⟩ := mem_map.1 h3
        have h5 : (σ⁻¹ * p.1) j = i := by
          rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
          exact h4.symm
        change (σ⁻¹ * p.1) j ∈ placesA K
        rw [h5]; exact hi
      · intro hx
        have h3 : σ x ∈ (placesA K).map p.1.toEmbedding := by
          rw [h2]; exact mem_map.2 ⟨x, hx, rfl⟩
        obtain ⟨i, hi, h4⟩ := mem_map.1 h3
        refine mem_map.2 ⟨i, hi, ?_⟩
        change (σ⁻¹ * p.1) i = x
        rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
        exact h4
    have h6 : (placesA K).map (f p).toEmbedding =
        ((placesA K).map (σ⁻¹ * p.1).toEmbedding).map (κ ⟨p.2, h⟩).toEmbedding := by
      rw [hf, map_map]
      rfl
    rw [h6, h1, hκ]
  have hle : ((univ.filter (Good u)) ×ˢ (univ : Finset (J K)).powersetCard K).card ≤
      (univ : Finset (Perm (J K))).card := by
    refine card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro p hp q hq hpq
    have hp' := mem_coe.1 hp
    have hq' := mem_coe.1 hq
    have h2 : p.2 = q.2 := by rw [← himg p hp', ← himg q hq', hpq]
    obtain ⟨ρ, s⟩ := p
    obtain ⟨τ, t⟩ := q
    dsimp only at h2
    subst h2
    obtain ⟨h, _, hf⟩ := hmem _ hp'
    obtain ⟨h', _, hf'⟩ := hmem _ hq'
    rw [hf, hf'] at hpq
    have h3 := mul_left_cancel (mul_left_cancel hpq)
    dsimp only at h3
    rw [h3]
  rwa [card_product, card_powersetCard, hJ, card_univ] at hle

/-! ### Training -/

/-- What a synapse sees in one presentation: the activity of its input, and the label. -/
abbrev Obs := Bool × Bool

/-- The weight of task input `i` after training. `π s` is the task input at synapse `s`, `g s` is the rule of synapse
`s`, and `e` is the training sequence. -/
def learned {K T : ℕ} (g : Input K → (Fin T → Obs) → ℝ) (e : Fin T → Example K) (π : Perm (Input K))
    (i : Input K) : ℝ :=
  g (π.symm i) fun t => (active (e t) i, (e t).1)

/-- Reorder the positive and the negative examples by `ρ`. -/
def reorder {K : ℕ} (ρ : Perm (J K)) : Perm (Example K) := Equiv.prodCongr (Equiv.refl _) ρ.symm

/-- `ρ` on the inputs `a k`, `b k`, with `α` and `β` fixed. -/
def onInputs {K : ℕ} (ρ : Perm (J K)) : Perm (Input K) := Equiv.sumCongr (Equiv.refl _) ρ

/-- Reordering the examples permutes the histories of the inputs `a k`, `b k`. -/
theorem active_reorder {K : ℕ} (ρ : Perm (J K)) (e : Example K) (j : J K) :
    active (reorder ρ e) (.inr j) = active e (.inr (ρ j)) := by
  simp [active, reorder, Equiv.eq_symm_apply]

theorem learned_reorder {K T : ℕ} (g : Input K → (Fin T → Obs) → ℝ) (e : Fin T → Example K)
    (π : Perm (Input K)) (ρ : Perm (J K)) (j : J K) :
    learned g (fun t => reorder ρ (e t)) ((onInputs ρ)⁻¹ * π) (.inr j) = learned g e π (.inr (ρ j)) := by
  have h1 : ((onInputs ρ)⁻¹ * π).symm (.inr j) = π.symm (.inr (ρ j)) := by
    rw [Equiv.symm_apply_eq, Perm.mul_apply, Equiv.apply_symm_apply, Perm.eq_inv_iff_eq]
    simp [onInputs]
  unfold learned
  rw [h1]
  simp only [active_reorder]
  rfl

open Classical in
/-- The probability that training solves the task, for a law `p` of the training sequence and a uniform assignment `π` of
the inputs to the synapses. The threshold `H` may depend on everything. -/
def success {K T : ℕ} (p : (Fin T → Example K) → ℝ) (g : Input K → (Fin T → Obs) → ℝ)
    (H : (Fin T → Example K) → Perm (Input K) → ℝ) : ℝ :=
  (∑ x : (Fin T → Example K) × Perm (Input K), p x.1 * if Solves (learned g x.1 x.2) (H x.1 x.2) then 1 else 0) /
    Fintype.card (Perm (Input K))

open Classical in
/-- **A teacher alone is not enough.** Let the law `p` of the training sequence be invariant under reordering the positive
and the negative examples. Then every local rule solves the task with probability at most `1 / C(2K, K)`. -/
theorem success_le {K T : ℕ} (p : (Fin T → Example K) → ℝ) (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1)
    (hinv : ∀ (ρ : Perm (J K)) (e : Fin T → Example K), p (fun t => reorder ρ (e t)) = p e)
    (g : Input K → (Fin T → Obs) → ℝ) (H : (Fin T → Example K) → Perm (Input K) → ℝ) :
    success p g H ≤ 1 / ((2 * K).choose K : ℝ) := by
  set F : (Fin T → Example K) × Perm (Input K) → ℝ := fun x =>
    p x.1 * if Solves (learned g x.1 x.2) (H x.1 x.2) then 1 else 0 with hF
  set P : ℝ := ((Fintype.card (Perm (J K)) : ℕ) : ℝ) with hP
  set Q : ℝ := ((Fintype.card (Perm (Input K)) : ℕ) : ℝ) with hQ
  set C : ℝ := (((2 * K).choose K : ℕ) : ℝ) with hC
  have hP0 : 0 < P := Nat.cast_pos.2 Fintype.card_pos
  have hQ0 : 0 < Q := Nat.cast_pos.2 Fintype.card_pos
  have hC0 : 0 < C := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  -- the change of variables
  let Φ : Perm (J K) → ((Fin T → Example K) × Perm (Input K)) ≃ ((Fin T → Example K) × Perm (Input K)) :=
    fun ρ => Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (reorder ρ)) (Equiv.mulLeft (onInputs ρ)⁻¹)
  have hΦ : ∀ ρ x, Φ ρ x = (fun t => reorder ρ (x.1 t), (onInputs ρ)⁻¹ * x.2) := fun _ _ => rfl
  have h1 : ∀ ρ, ∑ x, F x = ∑ x, F (Φ ρ x) := fun ρ => (Equiv.sum_comp (Φ ρ) F).symm
  have h2 : ∀ ρ x, F (Φ ρ x) ≤ p x.1 * if Good (fun j => learned g x.1 x.2 (.inr j)) ρ then 1 else 0 := by
    intro ρ x
    rw [hΦ, hF]
    dsimp only
    rw [hinv]
    refine mul_le_mul_of_nonneg_left ?_ (hp _)
    split_ifs with h3 h4
    · exact le_rfl
    · refine absurd (fun k l => ?_) h4
      have h5 := h3.lt k l
      rwa [learned_reorder, learned_reorder] at h5
    · exact zero_le_one
    · exact le_rfl
  have h3 : ∀ x : (Fin T → Example K) × Perm (Input K),
      (∑ ρ, if Good (fun j => learned g x.1 x.2 (.inr j)) ρ then (1 : ℝ) else 0) * C ≤ P := by
    intro x
    rw [Finset.sum_boole, hC, hP]
    exact_mod_cast card_good_mul_choose_le _
  have h4 : ∑ x : (Fin T → Example K) × Perm (Input K), p x.1 = Q := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hp1, mul_one]
  have h5 : P * (∑ x, F x) * C ≤ Q * P := by
    calc P * (∑ x, F x) * C = (∑ ρ, ∑ x, F (Φ ρ x)) * C := by
          rw [← Finset.sum_congr rfl fun ρ _ => h1 ρ, Finset.sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (∑ ρ, ∑ x : (Fin T → Example K) × Perm (Input K),
            p x.1 * if Good (fun j => learned g x.1 x.2 (.inr j)) ρ then 1 else 0) * C :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun x _ => h2 ρ x) hC0.le
      _ = ∑ x : (Fin T → Example K) × Perm (Input K),
            p x.1 * ((∑ ρ, if Good (fun j => learned g x.1 x.2 (.inr j)) ρ then (1 : ℝ) else 0) * C) := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ ∑ x : (Fin T → Example K) × Perm (Input K), p x.1 * P :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h3 x) (hp _)
      _ = Q * P := by rw [← Finset.sum_mul, h4]
  have h6 : (∑ x, F x) * C ≤ Q := by
    refine le_of_mul_le_mul_left ?_ hP0
    calc P * ((∑ x, F x) * C) = P * (∑ x, F x) * C := by ring
      _ ≤ Q * P := h5
      _ = P * Q := by ring
  change (∑ x, F x) / Q ≤ 1 / C
  rw [div_le_div_iff₀ hQ0 hC0, one_mul]
  exact h6

/-- The bound for rules and thresholds with a random seed `ω`, shared or private, that is independent of the training
sequence and of the assignment of the inputs. -/
theorem success_randomized_le {K T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (p : (Fin T → Example K) → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hp1 : ∑ e, p e = 1)
    (hinv : ∀ (ρ : Perm (J K)) (e : Fin T → Example K), p (fun t => reorder ρ (e t)) = p e)
    (g : Ω → Input K → (Fin T → Obs) → ℝ) (H : Ω → (Fin T → Example K) → Perm (Input K) → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (success p (g ω) (H ω)) ∂μ ≤ ENNReal.ofReal (1 / ((2 * K).choose K : ℝ)) := by
  calc ∫⁻ ω, ENNReal.ofReal (success p (g ω) (H ω)) ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (1 / ((2 * K).choose K : ℝ)) ∂μ :=
        MeasureTheory.lintegral_mono fun ω =>
          ENNReal.ofReal_le_ofReal (success_le p hp hp1 hinv (g ω) (H ω))
    _ = _ := by simp

/-- If all synapses follow the same deterministic rule `g`, training fails on the order `e` or on the order in which
the examples of `a k` and `b k` are exchanged in both classes. -/
theorem not_solves_both {K T : ℕ} (hK : 0 < K) (g : (Fin T → Obs) → ℝ) (e : Fin T → Example K) (θ θ' : ℝ) :
    ¬ (Solves (learned (fun _ => g) e 1) θ ∧
      Solves (learned (fun _ => g) (fun t => reorder (Equiv.prodCongr Equiv.boolNot (Equiv.refl _)) (e t)) 1) θ') := by
  rintro ⟨h1, h2⟩
  have h3 := h1.lt ⟨0, hK⟩ ⟨0, hK⟩
  have h4 := h2.lt ⟨0, hK⟩ ⟨0, hK⟩
  simp only [learned, active_reorder] at h3 h4
  exact lt_asymm h3 h4

/-- The hypotheses of `success_le` can hold: the uniform law on all sequences (independent uniform examples). -/
theorem uniform_law {K : ℕ} (hK : 0 < K) (T : ℕ) :
    ∃ p : (Fin T → Example K) → ℝ, (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      ∀ (ρ : Perm (J K)) (e : Fin T → Example K), p (fun t => reorder ρ (e t)) = p e := by
  have : Nonempty (Fin T → Example K) := ⟨fun _ => (true, (true, ⟨0, hK⟩))⟩
  refine ⟨fun _ => 1 / Fintype.card (Fin T → Example K), fun _ => by positivity, ?_, fun _ _ => rfl⟩
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

open Classical in
/-- The law of a training sequence in random order. The presentations are split into blocks by `c`, and `s` is any fixed
schedule. In block `b` the names of the examples are permuted by `σ b`, where the `σ b` are independent and uniform in a
group `G` of permutations of the examples. One block gives one pass, or many passes in the same random order; one block
per pass gives fresh random orders. -/
def orderLaw {K T : ℕ} {B : Type*} [Fintype B] (G : Subgroup (Perm (Example K))) (c : Fin T → B)
    (s : Fin T → Example K) (e : Fin T → Example K) : ℝ :=
  (∑ σ : B → G, if (fun t => (σ (c t) : Perm (Example K)) (s t)) = e then (1 : ℝ) else 0) / Fintype.card (B → G)

/-- Random orders meet the hypotheses of `success_le`, if `G` contains all `reorder ρ`. This holds for the group of all
permutations of the examples and for the group of those that preserve the labels. -/
theorem orderLaw_spec {K T : ℕ} {B : Type*} [Fintype B] (G : Subgroup (Perm (Example K)))
    (hG : ∀ ρ, reorder ρ ∈ G) (c : Fin T → B) (s : Fin T → Example K) :
    (∀ e, 0 ≤ orderLaw G c s e) ∧ ∑ e, orderLaw G c s e = 1 ∧
      ∀ (ρ : Perm (J K)) (e : Fin T → Example K),
        orderLaw G c s (fun t => reorder ρ (e t)) = orderLaw G c s e := by
  classical
  refine ⟨fun e => ?_, ?_, fun ρ e => ?_⟩
  · unfold orderLaw
    refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
    split_ifs <;> norm_num
  · unfold orderLaw
    rw [← Finset.sum_div, Finset.sum_comm]
    have h : ∀ σ : B → G, ∑ e : Fin T → Example K,
        (if (fun t => (σ (c t) : Perm (Example K)) (s t)) = e then (1 : ℝ) else 0) = 1 := by
      intro σ
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · unfold orderLaw
    congr 1
    let r : B → G := fun _ => ⟨reorder ρ, hG ρ⟩
    rw [← Equiv.sum_comp (Equiv.mulLeft r)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h : (fun t => ((Equiv.mulLeft r σ) (c t) : Perm (Example K)) (s t)) =
        fun t => reorder ρ ((σ (c t) : Perm (Example K)) (s t)) := rfl
    have h' : ((fun t => reorder ρ ((σ (c t) : Perm (Example K)) (s t))) = fun t => reorder ρ (e t)) ↔
        (fun t => (σ (c t) : Perm (Example K)) (s t)) = e := by
      constructor
      · intro h1
        funext t
        exact (reorder ρ).injective (congrFun h1 t)
      · intro h1
        funext t
        rw [← h1]
    rw [h]
    simp only [h']

/-- The permutations of the examples that preserve the labels. -/
def labelPreserving (K : ℕ) : Subgroup (Perm (Example K)) where
  carrier := {σ | ∀ e, (σ e).1 = e.1}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb e => by
    rw [Perm.mul_apply, ha, hb]
  inv_mem' := fun {a} ha e => by
    have h := ha (a⁻¹ e)
    have h' : a (a⁻¹ e) = e := Equiv.apply_symm_apply a e
    rw [h'] at h
    exact h.symm

theorem reorder_mem_labelPreserving {K : ℕ} (ρ : Perm (J K)) : reorder ρ ∈ labelPreserving K :=
  fun _ => rfl

/-- **The bound for random orders.** In every block of presentations the positive examples and the negative examples of a
fixed schedule are permuted uniformly at random. -/
theorem success_random_order_le {K T : ℕ} {B : Type*} [Fintype B] (c : Fin T → B) (s : Fin T → Example K)
    (g : Input K → (Fin T → Obs) → ℝ) (H : (Fin T → Example K) → Perm (Input K) → ℝ) :
    success (orderLaw (labelPreserving K) c s) g H ≤ 1 / ((2 * K).choose K : ℝ) :=
  have h := orderLaw_spec (labelPreserving K) reorder_mem_labelPreserving c s
  success_le _ h.1 h.2.1 h.2.2 g H

/-- The same if all examples of the schedule are permuted uniformly at random, regardless of their labels. -/
theorem success_random_order_all_le {K T : ℕ} {B : Type*} [Fintype B] (c : Fin T → B) (s : Fin T → Example K)
    (g : Input K → (Fin T → Obs) → ℝ) (H : (Fin T → Example K) → Perm (Input K) → ℝ) :
    success (orderLaw ⊤ c s) g H ≤ 1 / ((2 * K).choose K : ℝ) :=
  have h := orderLaw_spec (⊤ : Subgroup (Perm (Example K))) (fun _ => Subgroup.mem_top _) c s
  success_le _ h.1 h.2.1 h.2.2 g H

end TeacherForced
