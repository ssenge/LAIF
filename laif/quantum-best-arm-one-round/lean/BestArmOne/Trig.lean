import Mathlib

/-!
# Output probabilities of query circuits are trigonometric polynomials

`TP d` is the space of functions `ℝ → ℂ` spanned by `θ ↦ exp(ikθ)` with `|k| ≤ d`. A circuit is a
product of matrix-valued functions of the oracle angle `θ`. Steps with constant entries have degree
0, and query steps, whose entries lie in `TP 1` (as for the rotation `R_y(2θ)`, its inverse and their
controlled versions), have degree 1. After `q` query steps every amplitude lies in `TP q` and every
output probability in `TP (2q)`.
-/

namespace BestArmOne

open Complex ComplexConjugate

/-- The character `θ ↦ exp(ikθ)`. -/
noncomputable def ch (k : ℤ) : ℝ → ℂ := fun θ => exp (k * θ * I)

/-- Trigonometric polynomials of degree at most `d`. -/
noncomputable def TP (d : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ k : ℤ, |k| ≤ d ∧ f = ch k}

theorem ch_mul (k l : ℤ) : ch k * ch l = ch (k + l) := by
  funext θ; simp only [ch, Pi.mul_apply, ← exp_add]; push_cast; ring_nf

theorem ch_mem {k : ℤ} {d : ℕ} (h : |k| ≤ d) : ch k ∈ TP d :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem TP_mono {d e : ℕ} (h : d ≤ e) : TP d ≤ TP e := by
  apply Submodule.span_mono
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans (by exact_mod_cast h), rfl⟩

/-- Degrees add under products. -/
theorem TP_mul {d e : ℕ} {f g : ℝ → ℂ} (hf : f ∈ TP d) (hg : g ∈ TP e) : f * g ∈ TP (d + e) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [TP, TP, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨k + l, ?_, ch_mul k l⟩
  push_cast
  exact (abs_add_le k l).trans (add_le_add hk hl)

/-- Constants have degree 0. -/
theorem const_mem (c : ℂ) (d : ℕ) : (fun _ : ℝ => c) ∈ TP d := by
  have h1 : (fun _ : ℝ => c) = c • ch 0 := by funext θ; simp [ch]
  rw [h1]; exact Submodule.smul_mem _ _ (ch_mem (by simp))

/-- Pointwise conjugation preserves the degree. -/
theorem conj_mem {d : ℕ} {f : ℝ → ℂ} (hf : f ∈ TP d) : (fun θ => conj (f θ)) ∈ TP d := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have : (fun θ => conj (ch k θ)) = ch (-k) := by
      funext θ; simp only [ch, ← exp_conj, map_mul, conj_ofReal, conj_I, map_intCast]
      push_cast; ring_nf
    rw [this]; exact ch_mem (by simpa using hk)
  | zero => convert (TP d).zero_mem using 1; funext θ; simp
  | add x y _ _ hx hy =>
    have : (fun θ => conj ((x + y) θ)) = (fun θ => conj (x θ)) + (fun θ => conj (y θ)) := by
      funext θ; simp
    rw [this]; exact (TP d).add_mem hx hy
  | smul a x _ hx =>
    have : (fun θ => conj ((a • x) θ)) = conj a • (fun θ => conj (x θ)) := by
      funext θ; simp
    rw [this]; exact (TP d).smul_mem _ hx

/-- `|f|²` has twice the degree of `f`. -/
theorem normSq_mem {d : ℕ} {f : ℝ → ℂ} (hf : f ∈ TP d) :
    (fun θ => ((normSq (f θ) : ℝ) : ℂ)) ∈ TP (2 * d) := by
  have h : (fun θ => ((normSq (f θ) : ℝ) : ℂ)) = f * (fun θ => conj (f θ)) := by
    funext θ; simp [mul_conj]
  rw [h, two_mul]; exact TP_mul hf (conj_mem hf)

/-- `cos θ` and `sin θ` have degree 1. -/
theorem cos_mem : (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) ∈ TP 1 := by
  have h : (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) = (1 / 2 : ℂ) • ch 1 + (1 / 2 : ℂ) • ch (-1) := by
    funext θ
    simp only [ch, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_cos, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul]
    rw [cos.eq_def]; ring_nf
  rw [h]
  exact (TP 1).add_mem ((TP 1).smul_mem _ (ch_mem (by simp)))
    ((TP 1).smul_mem _ (ch_mem (by simp)))

theorem sin_mem : (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) ∈ TP 1 := by
  have h : (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) =
      (-I / 2 : ℂ) • ch 1 + (I / 2 : ℂ) • ch (-1) := by
    funext θ
    simp only [ch, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sin, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul]
    rw [sin.eq_def]; ring_nf
  rw [h]
  exact (TP 1).add_mem ((TP 1).smul_mem _ (ch_mem (by simp)))
    ((TP 1).smul_mem _ (ch_mem (by simp)))

/-- A matrix-valued function of `θ` has entries of degree at most `d`. -/
def Entries {m : ℕ} (F : ℝ → Matrix (Fin m) (Fin m) ℂ) (d : ℕ) : Prop :=
  ∀ i j, (fun θ => F θ i j) ∈ TP d

theorem Entries.mul {m d e : ℕ} {F G : ℝ → Matrix (Fin m) (Fin m) ℂ} (hF : Entries F d)
    (hG : Entries G e) : Entries (fun θ => F θ * G θ) (d + e) := by
  intro i j
  have h : (fun θ => (F θ * G θ) i j) =
      ∑ k, (fun θ => F θ i k) * (fun θ => G θ k j) := by
    funext θ; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h]; exact Submodule.sum_mem _ fun k _ => TP_mul (hF i k) (hG k j)

theorem Entries.one {m : ℕ} : Entries (fun _ : ℝ => (1 : Matrix (Fin m) (Fin m) ℂ)) 0 :=
  fun i j => const_mem _ 0

/-- A circuit: a list of steps, each a matrix function of `θ` with a flag for query steps. If
constant steps have constant entries and query steps have entries in `TP 1`, the product has
entries of degree at most the number of query steps. -/
theorem circuit_entries {m : ℕ} (L : List ((ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool))
    (hL : ∀ x ∈ L, Entries x.1 (if x.2 then 1 else 0)) :
    Entries (fun θ => (L.map fun x : (ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool => x.1 θ).prod) (L.countP fun x => x.2) := by
  induction L with
  | nil => simpa using (Entries.one (m := m))
  | cons x L ih =>
    have hx := hL x (by simp)
    have hrest := ih fun y hy => hL y (by simp [hy])
    have := Entries.mul hx hrest
    simp only [List.map_cons, List.prod_cons, List.countP_cons]
    cases hb : x.2 <;> simp only [hb, if_true, if_false] at this ⊢ <;>
      [exact (by simpa using this); exact (by simpa [add_comm] using this)]

/-- Output probabilities. For a circuit with `q` query steps applied to a fixed initial vector, the
probability of any set `S` of measurement outcomes is a trigonometric polynomial of degree at most
`2q` in the oracle angle. -/
theorem output_prob_mem {m : ℕ} (L : List ((ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool))
    (hL : ∀ x ∈ L, Entries x.1 (if x.2 then 1 else 0)) (v : Fin m → ℂ) (S : Finset (Fin m)) :
    (fun θ => ((∑ j ∈ S, normSq (((L.map fun x : (ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool => x.1 θ).prod).mulVec v j) : ℝ) : ℂ)) ∈
      TP (2 * L.countP fun x => x.2) := by
  have hE := circuit_entries L hL
  have hamp : ∀ j, (fun θ => ((L.map fun x : (ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool => x.1 θ).prod).mulVec v j) ∈
      TP (L.countP fun x => x.2) := by
    intro j
    have h : (fun θ => ((L.map fun x : (ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool => x.1 θ).prod).mulVec v j) =
        ∑ k, v k • (fun θ => ((L.map fun x : (ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool => x.1 θ).prod) j k) := by
      funext θ; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hE j k)
  have h : (fun θ => ((∑ j ∈ S, normSq (((L.map fun x : (ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool => x.1 θ).prod).mulVec v j) : ℝ) : ℂ)) =
      ∑ j ∈ S, (fun θ => ((normSq (((L.map fun x : (ℝ → Matrix (Fin m) (Fin m) ℂ) × Bool => x.1 θ).prod).mulVec v j) : ℝ) : ℂ)) := by
    funext θ; simp [Finset.sum_apply]
  rw [h]; exact Submodule.sum_mem _ fun j _ => normSq_mem (hamp j)

/-- Averaging over the other arms keeps the degree: if `f ω θ = Σ_{|k| ≤ d} c_k(ω) exp(ikθ)` with
integrable coefficients, then `θ ↦ ∫ f ω θ dμ` lies in `TP d`. -/
theorem integral_mem {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (d : ℕ)
    (c : ℤ → Ω → ℂ) (hc : ∀ k, MeasureTheory.Integrable (c k) μ) (f : Ω → ℝ → ℂ)
    (hf : ∀ ω θ, f ω θ = ∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k ω * ch k θ) :
    (fun θ => ∫ ω, f ω θ ∂μ) ∈ TP d := by
  have h : (fun θ => ∫ ω, f ω θ ∂μ) =
      ∑ k ∈ Finset.Icc (-(d : ℤ)) d, (∫ ω, c k ω ∂μ) • ch k := by
    funext θ
    simp only [hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [MeasureTheory.integral_finsetSum _ fun k _ => (hc k).mul_const _]
    exact Finset.sum_congr rfl fun k _ => MeasureTheory.integral_mul_const _ _
  rw [h]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (ch_mem ?_)
  rw [Finset.mem_Icc] at hk; exact abs_le.2 hk

/-! ### Content -/

/-- The rotation oracle `R_y(2θ)` is a query step: its entries lie in `TP 1`. -/
theorem rotation_entries :
    Entries (fun θ : ℝ => !![((Real.cos θ : ℝ) : ℂ), -((Real.sin θ : ℝ) : ℂ);
      ((Real.sin θ : ℝ) : ℂ), ((Real.cos θ : ℝ) : ℂ)]) 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [-ofReal_cos, -ofReal_sin]
  · exact cos_mem
  · convert (TP 1).neg_mem sin_mem using 1
  · exact sin_mem
  · exact cos_mem

/-- Degree 0 means constant: `TP 0` contains only constant functions. -/
theorem TP_zero_const {f : ℝ → ℂ} (hf : f ∈ TP 0) : ∀ θ, f θ = f 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have : k = 0 := abs_nonpos_iff.1 (by simpa using hk)
    subst this; intro θ; simp [ch]
  | zero => intro θ; rfl
  | add x y _ _ hx hy => intro θ; simp [hx θ, hy θ]
  | smul a x _ hx => intro θ; simp [hx θ]

/-- One query followed by a Hadamard gate: the probability `1/2 + sin θ cos θ` of outcome 0 has
degree 2 and is not constant, so the degree bound of `output_prob_mem` is not vacuous. -/
theorem one_query_example :
    (fun θ : ℝ => (((1 / 2 + Real.sin θ * Real.cos θ : ℝ)) : ℂ)) ∈ TP 2 ∧
    (fun θ : ℝ => (((1 / 2 + Real.sin θ * Real.cos θ : ℝ)) : ℂ)) ∉ TP 0 := by
  constructor
  · have h : (fun θ : ℝ => (((1 / 2 + Real.sin θ * Real.cos θ : ℝ)) : ℂ)) =
        (fun _ => (1 / 2 : ℂ)) + (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) *
          (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) := by
      funext θ; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring
    have h2 := TP_mul sin_mem cos_mem
    rw [show (1 : ℕ) + 1 = 2 from rfl] at h2
    rw [h]; exact (TP 2).add_mem (const_mem _ 2) h2
  · intro h
    have := TP_zero_const h (Real.pi / 4)
    simp only [Real.sin_pi_div_four, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four,
      add_zero] at this
    have h2 : (√2 / 2 * (√2 / 2) : ℝ) = 1 / 2 := by
      rw [show (√2 / 2 * (√2 / 2) : ℝ) = (√2) ^ 2 / 4 by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h2] at this
    norm_num at this

end BestArmOne
