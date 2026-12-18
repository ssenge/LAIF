import U08T3_Odd
import LegGen

/-!
# Recovery of the shift, normalized form and character

A batch consists of independent samples of a single circuit. A product batch
retains both lists of outcomes, so a union bound can use their exact marginals.
-/

open Finset Matrix LegModel LegOdd
open scoped Classical
noncomputable section
namespace U08T3

def miss (P : Prop) : ℝ := if P then 0 else 1

/-- A normalized sample distribution and a bound on failure after M samples. -/
structure Batch {X : Type*} [Fintype X] (μ : X → ℝ) (M : ℕ)
    (P : List X → Prop) (e : ℝ) : Prop where
  nn : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1
  bound : runsExp μ M (fun L => miss (P L)) ≤ e

section
variable {X Y : Type*} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {M : ℕ} {P : List X → Prop} {Q : List Y → Prop} {a b : ℝ}

theorem Batch.pair (h : Batch μ M P a) (k : Batch ν M Q b) :
    Batch (pairPmf μ ν) M (fun L => P (L.map Prod.fst) ∧ Q (L.map Prod.snd)) (a + b) := by
  have hn := pairPmf_nonneg h.nn k.nn
  refine ⟨hn, by rw [pairPmf_sum, h.total, k.total, one_mul], ?_⟩
  refine le_trans (runsExp_mono hn M (g' := fun L =>
    miss (P (L.map Prod.fst)) + miss (Q (L.map Prod.snd))) ?_) ?_
  · intro L _
    by_cases hp : P (L.map Prod.fst) <;> by_cases hq : Q (L.map Prod.snd) <;>
      norm_num [miss, hp, hq]
  · rw [runsExp_add, runsExp_pair_fst μ ν k.total M (fun L => miss (P L)),
      runsExp_pair_snd μ ν h.total M (fun L => miss (Q L))]
    exact add_le_add h.bound k.bound

theorem Batch.imp (h : Batch μ M P a) {R : List X → Prop}
    (f : ∀ L, P L → R L) : Batch μ M R a := by
  refine ⟨h.nn, h.total, le_trans (runsExp_mono h.nn M ?_) h.bound⟩
  intro L _
  by_cases hp : P L
  · simp [miss, hp, f L hp]
  · unfold miss
    rw [if_neg hp]
    split <;> norm_num

end

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section Output
variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
  (s : Fin n → F) (D : F)

/-- The last query is at the negative of the estimated shift. -/
def Recovered (t : Fin n → F) (C : Matrix (Fin n) (Fin n) F) : Prop :=
  t = s ∧ C = D⁻¹ • A ∧ χ (-1) * χ (LegB.fval A s D (-t)) = χ D ∧ OutOK χ A s D t C

theorem recovered_true (hq : χ.IsQuadratic) (hdet : IsUnit A.det) (hD : D ≠ 0) :
    Recovered χ A s D s (D⁻¹ • A) := by
  refine ⟨rfl, rfl, ?_, OutOK_true χ hq A hdet s hD⟩
  have hf : LegB.fval A s D (-s) = -D := by simp [LegB.fval]
  rw [hf, show -D = (-1) * D by ring, map_mul, ← mul_assoc,
    LegendreRecon.chi_mul_self χ hq (by simp : (-1 : F) ≠ 0), one_mul]

def EvenHit (L : List (Outcome n F)) : Prop :=
  Good A s D χ L ∧ ∃ u, recover L = some u ∧
    Recovered χ A s D u.1 (Matrix.vecMulVec u.1 u.1 - u.2)⁻¹

theorem evenHit_of_good (hq : χ.IsQuadratic) (hdet : IsUnit A.det) (hD : D ≠ 0)
    (L : List (Outcome n F)) (h : Good A s D χ L) : EvenHit χ A s D L := by
  refine ⟨h, uTrue A s D, h.1, ?_⟩
  change Recovered χ A s D s (Matrix.vecMulVec s s - Mtrue A s D)⁻¹
  have hB : Matrix.vecMulVec s s - Mtrue A s D = D • A⁻¹ := by unfold Mtrue; abel
  have hi : (D • A⁻¹)⁻¹ = D⁻¹ • A := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hD, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  rw [hB, hi]
  exact recovered_true χ A s D hq hdet hD

/-- Below 62 elements the error allowance of a single batch already exceeds one. -/
theorem circuit_batch (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive)
    (h2 : (2 : F) ≠ 0) (hn : Even n) (hn2 : 2 ≤ n) (hA : A.IsSymm)
    (hdet : IsUnit A.det) (hD : D ≠ 0) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns n : ℝ) + 16 * Real.log (1 / δ) ≤ M) :
    Batch (circDist χ ψ A s D) M (Good A s D χ) (δ + 2 * M / Fintype.card F) := by
  have hnrm : ∑ o, circDist χ ψ A s D o = 1 := LegCirc3.measDist_sum χ ψ A s D hψ
  have hnn := circDist_nonneg χ ψ A s D
  refine ⟨hnn, hnrm, ?_⟩
  by_cases hl : (62 : ℝ) ≤ Fintype.card F
  · have h := even_failure_circuit χ ψ A s hχ hq hψ h2 hn hn2 hA hdet hD hl δ hδ hδ1 M hM
    refine le_trans (runsExp_mono hnn M ?_) h
    intro L _
    by_cases hg : Good A s D χ L <;> simp [miss, hg]
  · have hd : 5 ≤ numUnknowns n := by
      have hh : 6 ≤ n * (n + 1) := by nlinarith
      unfold numUnknowns
      omega
    have hdr : (5 : ℝ) ≤ numUnknowns n := by exact_mod_cast hd
    have hlog := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ1) : 1 ≤ 1 / δ)
    have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have he : (1 : ℝ) ≤ 2 * M / Fintype.card F := by
      rw [le_div_iff₀ hq0]
      linarith
    refine le_trans (runsExp_mono hnn M (g' := fun _ => 1) ?_) ?_
    · intro L _
      unfold miss
      split <;> norm_num
    · rw [runsExp_one hnrm]
      linarith

end Output

section Sections
variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {m : ℕ}
  (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (s : Fin (m + 1) → F)
  (D : F) (ν : Fin 3 → Fin (m + 1) → F) (β : F)

/-- Each section uses the restricted oracle distribution and its even dimensional solve. -/
theorem section_batch (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive)
    (h2 : (2 : F) ≠ 0) (hm : Even m) (hm2 : 2 ≤ m)
    (hA : A.IsSymm) (hdet : IsUnit A.det) (hg : Generic A s D ν β)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤ M)
    (i : Fin 3) (b : F) (hb : LegE.DH A s D (ν i) b ≠ 0) :
    Batch (hpC χ ψ A s D ν i b) M (RecAt A s D ν i b)
      (δ / 7 + 2 * M / Fintype.card F) := by
  have hν := hg.ind.ne_zero i
  have hd : rD A s D (ν i) b ≠ 0 := by
    rw [rD_eq A s D hA hdet hν (hg.Q i) b]
    exact hb
  have he : 1 / (δ / 7) = 7 / δ := by field_simp
  have h := circuit_batch χ ψ (rA A (ν i)) (rS A s (ν i) b) (rD A s D (ν i) b)
    hχ hq hψ h2 hm hm2 (rA_symm A hA _) (rA_unit A hA hdet hν (hg.Q i)) hd
    (δ / 7) (by positivity) (by linarith) M (by rw [he]; exact hM)
  exact h.imp (R := RecAt A s D ν i b) fun _ hx => hx.1

/-- Two pairs of parallel sections determine the shift. -/
theorem centre_batch (hA : A.IsSymm) (hdet : IsUnit A.det) (hg : Generic A s D ν β)
    {M : ℕ} {e : ℝ} (hb : ∀ i b, LegE.DH A s D (ν i) b ≠ 0 →
      Batch (hpC χ ψ A s D ν i b) M (RecAt A s D ν i b) e) :
    Batch (mu1C χ ψ A s D ν β) M (fun L => sEst ν β L = s) (e + e + (e + e)) := by
  have h := ((hb 0 β hg.D00).pair (hb 0 _ hg.D01)).pair
    ((hb 1 β hg.D10).pair (hb 1 _ hg.D11))
  refine h.imp (R := fun L => sEst ν β L = s) ?_
  intro L hL
  simp only [List.map_map, Function.comp_def] at hL
  obtain ⟨⟨a,b⟩,c,d⟩ := hL
  have hi : LinearIndependent F ![ν 0, ν 1] := by
    have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢
    convert hg.ind.comp ![0, 1] hinj using 1
    ext i
    fin_cases i <;> rfl
  have hν : ∀ i, ν i ≠ 0 := fun i => hg.ind.ne_zero i
  unfold sEst
  rw [centreOf_eq hA hdet s D (hν 0) (hg.Q 0) β a,
    centreOf_eq hA hdet s D (hν 0) (hg.Q 0) (β + 1) b,
    centreOf_eq hA hdet s D (hν 1) (hg.Q 1) β c,
    centreOf_eq hA hdet s D (hν 1) (hg.Q 1) (β + 1) d]
  exact lineInter_eq hdet s hi (hg.Q 0) (hg.Q 1) (by simp)

/-- The three sections at the true centre all have constant parameter D. -/
theorem matrix_batch (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0)
    (hg : Generic A s D ν β) {M : ℕ} {e : ℝ}
    (hb : ∀ i b, LegE.DH A s D (ν i) b ≠ 0 →
      Batch (hpC χ ψ A s D ν i b) M (RecAt A s D ν i b) e) :
    Batch (mu2C χ ψ A s D ν s) M (fun R => cEst ν R = D⁻¹ • A) (e + e + e) := by
  have ht : ∀ i, LegE.DH A s D (ν i) (-(ν i ⬝ᵥ s)) ≠ 0 := fun i => by
    rw [(LegE.through_neg_s A s (ν i) D).2]
    exact hD
  have h := ((hb 0 _ (ht 0)).pair (hb 1 _ (ht 1))).pair (hb 2 _ (ht 2))
  refine h.imp (R := fun R => cEst ν R = D⁻¹ • A) ?_
  intro R hR
  simp only [List.map_map, Function.comp_def] at hR
  obtain ⟨⟨a,b⟩,c⟩ := hR
  unfold cEst
  apply Cest_eq hg.ind
  intro i
  fin_cases i
  · exact Gmat_eq hA hdet s hD (hg.ind.ne_zero 0) (hg.Q 0) a
  · exact Gmat_eq hA hdet s hD (hg.ind.ne_zero 1) (hg.Q 1) b
  · exact Gmat_eq hA hdet s hD (hg.ind.ne_zero 2) (hg.Q 2) c

end Sections
end U08T3
