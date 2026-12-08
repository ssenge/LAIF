import Mathlib

/-!
# The error budget of Lemma E

The arithmetic of the invariant of Lemma E, in abstract form.

* `lemmaE_step`: in each of the three cases of the proof, the value `e` at a new portal is at
  most a candidate, which is either an approximate distance with error at most `t = 4δΔ̃` or a
  sum `h + e_c` whose terms are bounded as in the proof. Then `e ≤ d + err_A + (2ρ + η + t)`.
* `lemmaE_root`: a `(1 + δ)`-approximate distance of a pair at distance at most `4Δ̃` has
  error at most `4δΔ̃`.
* `lemmaE_bound`: errors that grow by at most `2ρ + η + 4δΔ̃` per level from `4δΔ̃` at the
  root are at most `k (2ρ + η + 4δΔ̃) + 4δΔ̃` at depth `k`.
* `lemmaB_gap`: along the tree path up from `x`, with values `ℓ` that never increase, if the
  bucket `⌊ℓ/ρ⌋` does not drop before the vertex `z`, then every vertex `y` up to `z` has
  `ℓ(x) - ℓ(y) < ρ`.
* `lemma1_count`: the count of net points from disjoint balls (unit lengths, integer `ρ`).
* `lemma5_upper_c`, `lemma5_lower_c`: the two bounds of case (c) of Lemma 5.
* `lemma5_max`: an estimate that is the maximum of values, each at most some distance plus `A`,
  and for every vertex at least one value at least its distance minus `B`, lies within
  `[ecc - B, ecc + A]`.
-/

namespace WDiamErr

/-- **Lemma E, one level.** Case (i): `π` avoids `P_A` and `b` is the approximate distance in
`G[X]`. Case (ii): `v ∈ P_A`, `h = h_v(p(v)) < ρ` and the parent row gives
`e_c(p(v)) ≤ d + ρ + err_A`. Case (iii): `v ∈ I_A`, `p` splits a shortest path into parts of
lengths `d₁ + d₂ = d`, `h < d₁ + ρ + η` by Lemmas B and C and (F2), and
`e_c(c″) < d₂ + ρ + err_A`. -/
theorem lemmaE_step (d e errA ρ η t : ℝ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (herr : 0 ≤ errA)
    (ht : 0 ≤ t)
    (hcase :
      (∃ b, e ≤ b ∧ b ≤ d + t) ∨
      (∃ h ec, e ≤ h + ec ∧ h < ρ ∧ ec ≤ d + ρ + errA) ∨
      (∃ h ec d₁ d₂, e ≤ h + ec ∧ h < d₁ + ρ + η ∧ ec < d₂ + ρ + errA ∧ d₁ + d₂ = d)) :
    e ≤ d + (errA + (2 * ρ + η + t)) := by
  rcases hcase with ⟨b, h1, h2⟩ | ⟨h, ec, h1, h2, h3⟩ | ⟨h, ec, d₁, d₂, h1, h2, h3, h4⟩
  · linarith
  · linarith
  · linarith

/-- **Lemma E, root.** `(1 + δ) d ≤ d + 4δΔ̃` when `0 ≤ d ≤ 4Δ̃` and `δ ≥ 0`. -/
theorem lemmaE_root (d δ Δ : ℝ) (hδ : 0 ≤ δ) (hd : d ≤ 4 * Δ) :
    (1 + δ) * d ≤ d + 4 * δ * Δ := by
  nlinarith

/-- **Lemma E, depth.** -/
theorem lemmaE_bound (err : ℕ → ℝ) (K t : ℝ) (h0 : err 0 ≤ t)
    (hstep : ∀ k, err (k + 1) ≤ err k + K) : ∀ k, err k ≤ k * K + t := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := hstep k
    push_cast
    linarith

/-- The hypotheses of `lemmaE_step` hold in case (iii) with `d = 2`, `ρ = η = err_A = t = 1`
and `e = 3.5`, above both `d` and `d + t`; so the added `2ρ + η` is used. -/
theorem lemmaE_step_nonvacuous :
    ∃ e : ℝ, ((∃ b, e ≤ b ∧ b ≤ 2 + 1) ∨
      (∃ h ec, e ≤ h + ec ∧ h < 1 ∧ ec ≤ 2 + 1 + 1) ∨
      (∃ h ec d₁ d₂ : ℝ, e ≤ h + ec ∧ h < d₁ + 1 + 1 ∧ ec < d₂ + 1 + 1 ∧ d₁ + d₂ = 2)) ∧
      2 + 1 < e := by
  refine ⟨3.5, Or.inr (Or.inr ⟨1.75, 1.75, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num⟩), by norm_num⟩

/-- `lemmaE_bound` is attained by `err k = k K + t`. -/
theorem lemmaE_bound_nonvacuous (K t : ℝ) :
    (fun k : ℕ => (k : ℝ) * K + t) 0 ≤ t ∧
      ∀ k, (fun k : ℕ => (k : ℝ) * K + t) (k + 1) ≤ (fun k : ℕ => (k : ℝ) * K + t) k + K := by
  refine ⟨by simp, fun k => by push_cast; linarith⟩

/-- **Lemma B, gap.** `s i` is the value `ℓ` of the `i`-th vertex on the tree path up from
`x = 0`. Values never increase, and the bucket `⌊s/ρ⌋` stays the same up to index `j` (the
vertex `z`). Then every vertex `y` at index `i ≤ j` (the first portal lies between `x` and
`z`) has `s 0 - s i < ρ`. -/
theorem lemmaB_gap (s : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ)
    (hmono : ∀ i, s (i + 1) ≤ s i)
    (hbucket : ∀ i < j, ⌊s (i + 1) / ρ⌋ = ⌊s i / ρ⌋) :
    ∀ i ≤ j, s 0 - s i < ρ := by
  have hb : ∀ i ≤ j, ⌊s i / ρ⌋ = ⌊s 0 / ρ⌋ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [hbucket i (by omega), ih (by omega)]
  have hanti : ∀ i, s i ≤ s 0 := by
    intro i
    induction i with
    | zero => exact le_refl _
    | succ i ih => exact (hmono i).trans ih
  intro i hi
  have h1 := hb i hi
  have hlo : (⌊s 0 / ρ⌋ : ℝ) * ρ ≤ s i := by
    rw [← h1]
    have := Int.floor_le (s i / ρ)
    rwa [le_div_iff₀ hρ] at this
  have hhi : s 0 < ((⌊s 0 / ρ⌋ : ℝ) + 1) * ρ := by
    have := Int.lt_floor_add_one (s 0 / ρ)
    rwa [div_lt_iff₀ hρ] at this
  nlinarith

/-- The hypotheses of `lemmaB_gap` hold for the values `2.9, 2.5, 2.1` with `ρ = 1` up to
`j = 2`, where the gap `0.8` is close to `ρ`; and a drop of the bucket at index `3` breaks
the bound: `2.9 - 1.5 ≥ 1`. -/
theorem lemmaB_gap_nonvacuous :
    let s : ℕ → ℝ := fun i => if i = 0 then 2.9 else if i = 1 then 2.5 else if i = 2 then 2.1
      else 1.5
    (∀ i, s (i + 1) ≤ s i) ∧ (∀ i < 2, ⌊s (i + 1) / 1⌋ = ⌊s i / 1⌋) ∧ s 0 - s 2 > 0.7 ∧
      ¬ (s 0 - s 3 < 1) := by
  intro s
  refine ⟨?_, ?_, by norm_num [s], by norm_num [s]⟩
  · intro i
    rcases i with _ | _ | _ | i <;> norm_num [s]
  · intro i hi
    interval_cases i <;> norm_num [s, Int.floor_eq_iff]

/-- **Net count, unit lengths.** `k` net points on a path system with `M` edges. For `ρ = 1`
there are at most `M + 1` points. For `ρ ≥ 2` and at least two points, the balls of radius
`⌊ρ/2⌋` around them are disjoint and each holds at least `⌊ρ/2⌋` edges, so
`k ⌊ρ/2⌋ ≤ M`. Then `k ≤ 1 + 3M/ρ`. -/
theorem lemma1_count (k M ρ : ℕ) (hρ : 1 ≤ ρ) (h1 : ρ = 1 → k ≤ M + 1)
    (h2 : 2 ≤ ρ → 2 ≤ k → k * (ρ / 2) ≤ M) : (k : ℝ) ≤ 1 + 3 * M / ρ := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hM : (0 : ℝ) ≤ 3 * M / ρ := by positivity
  rcases Nat.lt_or_ge ρ 2 with hlt | hge
  · have : ρ = 1 := by omega
    subst this
    have := h1 rfl
    have : (k : ℝ) ≤ M + 1 := by exact_mod_cast this
    simp only [Nat.cast_one, div_one]
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  · rcases Nat.lt_or_ge k 2 with hk | hk
    · have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
      linarith
    · have hb := h2 hge hk
      have h3 : ρ ≤ 3 * (ρ / 2) := by omega
      have hkρ : k * ρ ≤ 3 * M := by
        calc k * ρ ≤ k * (3 * (ρ / 2)) := Nat.mul_le_mul_left k h3
          _ = 3 * (k * (ρ / 2)) := by ring
          _ ≤ 3 * M := Nat.mul_le_mul_left 3 hb
      have : (k : ℝ) * ρ ≤ 3 * M := by exact_mod_cast hkρ
      have : (k : ℝ) ≤ 3 * M / ρ := by rw [le_div_iff₀ hρ']; linarith
      linarith

/-- The ball hypothesis of `lemma1_count` holds for `k = 4` points, `M = 8` edges and
`ρ = 4`; `k = 8` points would break the bound `1 + 3 · 8 / 4 = 7`, and the ball hypothesis
rules them out. -/
theorem lemma1_count_nonvacuous :
    4 * (4 / 2) ≤ 8 ∧ ¬ (((8 : ℕ) : ℝ) ≤ 1 + 3 * (8 : ℕ) / (4 : ℕ)) ∧ ¬ (8 * (4 / 2) ≤ 8) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Lemma 5 (c), upper bound.** `val ≤ e_u(p(b)) + w + ρR_C(i)` for the index `i` of
`p(o_b)`, with `w + ρR_C(i) ≤ τ_{v′}(ô_i) + η + 2k₀ρ`, `τ_{v′}(p(o_b)) < d(v′, b) + ρ` and
`e_u(p(b)) ≤ d(u, b) + ρ + err`; `b` lies on a shortest path, so `d(u, b) + d(b, v′) = d(u, v′)`. -/
theorem lemma5_upper_c (val eu wR τ dub dbv duv ρ η err k₀ : ℝ) (hval : val ≤ eu + wR)
    (hwR : wR ≤ τ + η + 2 * k₀ * ρ) (hτ : τ < dbv + ρ) (heu : eu ≤ dub + ρ + err)
    (hsplit : dub + dbv = duv) : val ≤ duv + (2 * k₀ + 2) * ρ + η + err := by
  nlinarith

/-- **Lemma 5 (c), lower bound.** Every term is at least `e_u(x(ô_i)) + τ_v(ô_i) - (2k₀+1)ρ`,
with `e_u(x) ≥ d(u, x)` (Lemma E), `τ_v(ô_i) ≥ d(v, x)` (F1) and the triangle inequality. -/
theorem lemma5_lower_c (term eu τ duv dux dvx ρ k₀ : ℝ)
    (hterm : eu + τ - (2 * k₀ + 1) * ρ ≤ term) (heu : dux ≤ eu) (hτ : dvx ≤ τ)
    (htri : duv ≤ dux + dvx) : duv - (2 * k₀ + 1) * ρ ≤ term := by
  linarith

/-- **Lemma 5, maximum.** -/
theorem lemma5_max {J W : Type*} (Js : Finset J) (Ws : Finset W) (hJ : Js.Nonempty)
    (hW : Ws.Nonempty) (f : J → ℝ) (d : W → ℝ) (A B : ℝ)
    (hup : ∀ j ∈ Js, ∃ v ∈ Ws, f j ≤ d v + A) (hlow : ∀ v ∈ Ws, ∃ j ∈ Js, d v - B ≤ f j) :
    Ws.sup' hW d - B ≤ Js.sup' hJ f ∧ Js.sup' hJ f ≤ Ws.sup' hW d + A := by
  constructor
  · obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' hW d
    obtain ⟨j, hj, h⟩ := hlow v hv
    rw [hmax]; exact h.trans (Finset.le_sup' f hj)
  · apply Finset.sup'_le
    intro j hj
    obtain ⟨v, hv, h⟩ := hup j hj
    linarith [Finset.le_sup' d hv]

/-- The hypotheses of `lemma5_max` hold for two values `1, 5` and two distances `2, 4` with
`A = B = 1`, and the largest value `5` lies above every distance. -/
theorem lemma5_max_nonvacuous :
    let f : Fin 2 → ℝ := ![1, 5]
    let d : Fin 2 → ℝ := ![2, 4]
    (∀ j ∈ (Finset.univ : Finset (Fin 2)), ∃ v ∈ (Finset.univ : Finset (Fin 2)), f j ≤ d v + 1) ∧
    (∀ v ∈ (Finset.univ : Finset (Fin 2)), ∃ j ∈ (Finset.univ : Finset (Fin 2)), d v - 1 ≤ f j) ∧
    ∀ v, d v < f 1 := by
  intro f d
  refine ⟨?_, ?_, ?_⟩
  · intro j _; fin_cases j
    · exact ⟨0, Finset.mem_univ _, by norm_num [f, d]⟩
    · exact ⟨1, Finset.mem_univ _, by norm_num [f, d]⟩
  · intro v _; fin_cases v
    · exact ⟨1, Finset.mem_univ _, by norm_num [f, d]⟩
    · exact ⟨1, Finset.mem_univ _, by norm_num [f, d]⟩
  · intro v; fin_cases v <;> norm_num [f, d]

end WDiamErr
