import Mathlib
import U07W1_Runs

/-!
# The tail sequence of repeated runs

The tail `Pr[T > n]` of Simon's procedure is computed from the joint law of `n` runs of the circuit,
each started from a fresh register. It equals the tail of the product law, so the bounds of the
gate-level statements hold with the runs as the semantics.
-/

open Finset SimonHCTR SimonHCTR.Simon HctrE HctrF U07T1 Targets Targets.Circuit U07Y U07M2

namespace U07W1

variable {D m : ℕ}

/-- `Pr[T > n]` computed from `n` runs of `c` started from `psi0`, each on its own register. -/
noncomputable def runTail (c : Circ D m) (psi0 : St D m) (d n : ℕ) : ℝ :=
  ∑ y : Fin n → Vec D, jointProb (allRuns n c (tensor fun _ => psi0)) y *
    HctrB.ind d (Submodule.span (ZMod 2) (Set.range y))

/-- The expected number of samples computed from the runs. -/
noncomputable def runExpected (c : Circ D m) (psi0 : St D m) (d : ℕ) : ℝ :=
  ∑' n, runTail c psi0 d n

theorem runTail_eq_lawTail (c : Circ D m) (psi0 : St D m) (d n : ℕ) :
    runTail c psi0 d n = lawTail (gateProb psi0 c) d n := by
  unfold runTail lawTail
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [joint_runs_prob]
  congr 2
  simp

theorem runExpected_eq_lawExpected (c : Circ D m) (psi0 : St D m) (d : ℕ) :
    runExpected c psi0 d = lawExpected (gateProb psi0 c) d := by
  unfold runExpected lawExpected
  exact tsum_congr fun n => runTail_eq_lawTail c psi0 d n

/-- Sampling statement with the runs as the semantics. -/
def RunSampling (c : Circ D m) (psi0 : St D m) (d : ℕ) (T : Set (Vec D)) (b : ℝ) : Prop :=
  (∀ (n : ℕ) (v : Fin n → Vec D), (∀ i, gateProb psi0 c (v i) ≠ 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = d →
      ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ t ∈ T) ∧
    Summable (runTail c psi0 d) ∧ runExpected c psi0 d ≤ b

theorem RunSampling.of_gate {c : Circ D m} {psi0 : St D m} {d : ℕ} {T : Set (Vec D)} {b : ℝ}
    (h : GateSampling (gateProb psi0 c) d T b) : RunSampling c psi0 d T b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · have : runTail c psi0 d = lawTail (gateProb psi0 c) d :=
      funext (runTail_eq_lawTail c psi0 d)
    rw [this]; exact h2
  · rw [runExpected_eq_lawExpected]; exact h3

/-- HCTR2 with the runs as the semantics: `n` runs use `n` oracle gates. -/
def Hctr2RunClaim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ∀ (π : Equiv.Perm K) (w : K) (k : HCTR2Key K 1), (⇑π = k.E) → k.lam = lamPoly 1 w →
    Function.Injective (fun S => k.X S 0) → HctrC.deltaMax π < 2 * 128 →
    ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
      (∀ n, oracleCountK n (xorCircuit (oracleOf e (encP k))) = n) ∧
      RunSampling (xorCircuit (oracleOf e (encP k))) ket0
        128 {t | e.symm t ∈ S2 k} 130

/-- CHCTR with the runs as the semantics. -/
def ChctrRunClaim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) (f : K → K) (_hf : Function.Injective f) : Prop :=
  ∀ (π1 π2 : Equiv.Perm K) (w1 w2 : K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
    w1 = f (π1 0) → w2 = f (π2 0) →
    k1.lam = lamPoly 2 w1 → k2.lam = lamPoly 2 w2 → (π1, π2) ∉ HctrC.badC (HctrG.WConc f) →
    (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
    ∀ e : (K × (Fin 2 → K)) ≃+ Vec 384,
      (∀ n, oracleCountK n (xorCircuit (oracleOf e (chctrEncP k1 k2))) = n) ∧
      RunSampling (xorCircuit (oracleOf e (chctrEncP k1 k2)))
        ket0 256 {t | e.symm t ∈ SC k1 k2} 258

/-- HCTR++ with the runs as the semantics. -/
def PPRunClaim (K F : Type) [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F]
    [CharP F 2] (ι : F ≃+ K × K) (M : HctrF.Model K F) (_hM : M.Good)
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 →
    ∀ (e : (K × (Fin 1 → K × K)) ≃+ Vec 384) (e' : (Fin 1 → K × K) ≃+ Vec 256),
      ((∀ n, oracleCountK n (xorCircuit (oracleOf e (encPP (keyOf ι M ω)))) = n) ∧
        RunSampling (xorCircuit (oracleOf e (encPP (keyOf ι M ω))))
          (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0) 256
          {t | e.symm t ∈ S1 (keyOf ι M ω)} 258) ∧
      ((∀ n, oracleCountK n (xorCircuit (oracleOf e (decPP (keyOf ι M ω)))) = n) ∧
        RunSampling (xorCircuit (oracleOf e (decPP (keyOf ι M ω))))
          (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0) 256
          {t | e.symm t ∈ S1 (keyOf ι M ω).swap} 258) ∧
      runExpected (xorCircuit (oracleOf e (encPP (keyOf ι M ω))))
          (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0) 256 +
        runExpected (xorCircuit (oracleOf e (decPP (keyOf ι M ω))))
          (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0) 256 ≤ 258 + 258

theorem oracleCountK_xorCircuit (n : ℕ) (f : Vec D → Vec D) :
    oracleCountK n (xorCircuit f) = n := by
  unfold oracleCountK
  rw [oracleCount_xorCircuit, mul_one]

/-- **Theorem 1 with the runs as the semantics.** -/
theorem theorem1_runs (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) (f : K → K) (hf : Function.Injective f)
    (K' F : Type) [CommRing K'] [CharP K' 2] [Fintype K'] [DecidableEq K'] [Field F]
    [CharP F 2] (hcard' : Fintype.card K' = 2 ^ 128) (ι : F ≃+ K' × K')
    (M : HctrF.Model K' F) (hM : M.Good) :
    Hctr2RunClaim K hcard ∧ ChctrRunClaim K hcard f hf ∧ PPRunClaim K' F ι M hM hcard' := by
  obtain ⟨h1, h2, h3⟩ := theorem1_gate_level K hcard f hf K' F hcard' ι M hM
  refine ⟨?_, ?_, ?_⟩
  · intro π w k hπ hlam hX hΔ e
    obtain ⟨-, hs⟩ := h1 π w k hπ hlam hX hΔ e
    exact ⟨fun n => oracleCountK_xorCircuit _ _, RunSampling.of_gate (c := xorCircuit (oracleOf e (encP k))) (psi0 := ket0) hs⟩
  · intro π1 π2 w1 w2 k1 k2 a b c d' g1 g2 hb hX1 hX2 e
    obtain ⟨-, hs⟩ := h2 π1 π2 w1 w2 k1 k2 a b c d' g1 g2 hb hX1 hX2 e
    exact ⟨fun n => oracleCountK_xorCircuit _ _, RunSampling.of_gate hs⟩
  · intro ω hω e e'
    obtain ⟨⟨-, hs1⟩, ⟨-, hs2⟩, hsum⟩ := h3 ω hω e e'
    refine ⟨⟨fun n => oracleCountK_xorCircuit _ _, RunSampling.of_gate hs1⟩,
      ⟨fun n => oracleCountK_xorCircuit _ _, RunSampling.of_gate hs2⟩, ?_⟩
    rw [runExpected_eq_lawExpected, runExpected_eq_lawExpected]
    exact hsum

end U07W1
