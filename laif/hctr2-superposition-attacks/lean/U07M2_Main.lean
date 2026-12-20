import Mathlib
import U07M2_Scheme
import U07V_Main

set_option exponentiation.threshold 1000

/-!
# Theorem 1 at the level of the quantum oracle gate

For each scheme the sampling law of the circuit `xorCircuit f`, with `f` the bit-level oracle of the
encryption map, is the Simon law of `g = Enc + id` read on bits. The three expected-query bounds
`130`, `258` and `258 + 258` hold with the sample law `gateProb` and one oracle gate per query.
-/

open Finset SimonHCTR SimonHCTR.Simon HctrE HctrF U07T1 Targets Targets.Circuit U07Y

namespace U07M2

variable {D m : ℕ}

/-! ## The sampling statements for an arbitrary sample law -/

/-- `Pr[T > n]` for the stopping time of Simon's procedure with sample law `P`. -/
noncomputable def lawTail (P : Vec D → ℝ) (d n : ℕ) : ℝ :=
  ∑ w : Fin n → Vec D, (∏ i, P (w i)) *
    HctrB.ind d (⊥ ⊔ Submodule.span (ZMod 2) (Set.range w))

/-- The expected number of samples `Σ_n Pr[T > n]` for the sample law `P`. -/
noncomputable def lawExpected (P : Vec D → ℝ) (d : ℕ) : ℝ := ∑' n, lawTail P d n

theorem lawTail_simonProb {β : Type*} [Fintype β] [DecidableEq β] (g : Vec D → β) (d n : ℕ) :
    lawTail (simonProb g) d n = HctrB.tailProb g d n := rfl

theorem lawExpected_simonProb {β : Type*} [Fintype β] [DecidableEq β] (g : Vec D → β) (d : ℕ) :
    lawExpected (simonProb g) d = HctrB.expectedSamples g d := rfl

/-- Sampling statement for the law `P`: samples in the support spanning dimension `d` have
orthogonal complement `T`, the expected number of samples is finite and at most `b`. -/
def GateSampling (P : Vec D → ℝ) (d : ℕ) (T : Set (Vec D)) (b : ℝ) : Prop :=
  (∀ (n : ℕ) (v : Fin n → Vec D), (∀ i, P (v i) ≠ 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = d →
      ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ t ∈ T) ∧
    Summable (lawTail P d) ∧ lawExpected P d ≤ b

/-- A gate-level sampling statement follows from the one for the Simon law of `g`. -/
theorem GateSampling.of_simon {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {e : X ≃+ Vec D} {Enc g : X → X} (hg : ∀ x, g x = Enc x + x) {d : ℕ} {T : Set (Vec D)} {b : ℝ}
    (h : (∀ (n : ℕ) (v : Fin n → Vec D), (∀ i, simonProb (bitFn e g) (v i) ≠ 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = d →
      ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ t ∈ T) ∧
      Summable (HctrB.tailProb (bitFn e g) d) ∧ HctrB.expectedSamples (bitFn e g) d ≤ b) :
    GateSampling (gateProb ket0 (xorCircuit (oracleOf e Enc))) d T b := by
  have hP : gateProb ket0 (xorCircuit (oracleOf e Enc)) = simonProb (bitFn e g) :=
    funext (scheme_law_full e Enc g hg)
  rw [GateSampling, hP]
  exact h

/-- The same for the retained part of the output. -/
theorem GateSampling.of_simon_rest {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B]
    [DecidableEq B] {e : A × B ≃+ Vec D} (e' : B ≃+ Vec m) {Enc : A × B → A × B} {g : A × B → B}
    (hg : ∀ x, g x = (Enc x).2 + x.2) (c : ℂ) (hc : ‖c‖ ^ 2 * (Nat.card A : ℝ) = 1)
    {d : ℕ} {T : Set (Vec D)} {b : ℝ}
    (h : (∀ (n : ℕ) (v : Fin n → Vec D), (∀ i, simonProb (bitFn e g) (v i) ≠ 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = d →
      ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ t ∈ T) ∧
      Summable (HctrB.tailProb (bitFn e g) d) ∧ HctrB.expectedSamples (bitFn e g) d ≤ b) :
    GateSampling (gateProb
      (liftOutput (e'.toAddMonoidHom.comp ((AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom)) c
        ket0) (xorCircuit (oracleOf e Enc))) d T b := by
  have hP : gateProb
      (liftOutput (e'.toAddMonoidHom.comp ((AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom)) c
        ket0) (xorCircuit (oracleOf e Enc)) = simonProb (bitFn e g) :=
    funext (scheme_law_rest e e' Enc g hg c hc)
  rw [GateSampling, hP]
  exact h

/-- The norm condition for `c = 2^(-64)` and `2^128` blocks. -/
theorem norm_c {K : Type*} [Fintype K] (hcard : Fintype.card K = 2 ^ 128) :
    ‖(((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ)‖ ^ 2 * (Nat.card K : ℝ) = 1 := by
  rw [Nat.card_eq_fintype_card, hcard, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  push_cast
  norm_num

/-! ## The three scheme-level laws -/

/-- HCTR2, `D = 256`: the circuit law is `simonProb (bitFn e (gp k))`. -/
theorem hctr2_gate_law {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k : HCTR2Key K 1) (e : (K × (Fin 1 → K)) ≃+ Vec 256) (y : Vec 256) :
    gateProb (liftOutput (AddMonoidHom.id (Vec 256)) 1 ket0)
      (xorCircuit (oracleOf e (encP k))) y = simonProb (bitFn e (HctrC.gp k)) y := by
  have h : liftOutput (AddMonoidHom.id (Vec 256)) 1 (ket0 : St 256 256) = ket0 := by
    funext p; exact one_mul _
  rw [h]
  exact scheme_law_full e (encP k) (HctrC.gp k) (fun x => rfl) y

/-- CHCTR, `D = 384`: the circuit law is `simonProb (bitFn e (gC k1 k2))`. -/
theorem chctr_gate_law {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k1 k2 : HCTR2Key K 2) (e : (K × (Fin 2 → K)) ≃+ Vec 384) (y : Vec 384) :
    gateProb (liftOutput (AddMonoidHom.id (Vec 384)) 1 ket0)
      (xorCircuit (oracleOf e (chctrEncP k1 k2))) y =
      simonProb (bitFn e (HctrC.gC k1 k2)) y := by
  have h : liftOutput (AddMonoidHom.id (Vec 384)) 1 (ket0 : St 384 384) = ket0 := by
    funext p; exact one_mul _
  rw [h]
  exact scheme_law_full e (chctrEncP k1 k2) (HctrC.gC k1 k2) (fun x => rfl) y

/-- The projection of the `3n` output qubits onto the retained `2n` bits. -/
def restProj {K : Type*} [CommRing K] (e : (K × (Fin 1 → K × K)) ≃+ Vec 384)
    (e' : (Fin 1 → K × K) ≃+ Vec 256) : Vec 384 →+ Vec 256 :=
  e'.toAddMonoidHom.comp ((AddMonoidHom.snd K (Fin 1 → K × K)).comp e.symm.toAddMonoidHom)

/-- HCTR++ encryption, `D = 384`, retained part of `2n = 256` bits, `c = 2^(-64)`. -/
theorem pp_gate_law {K : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k : HCTRppKey K 1) (e : (K × (Fin 1 → K × K)) ≃+ Vec 384)
    (e' : (Fin 1 → K × K) ≃+ Vec 256) (hcard : Fintype.card K = 2 ^ 128) (y : Vec 384) :
    gateProb (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0)
      (xorCircuit (oracleOf e (encPP k))) y = simonProb (bitFn e (gpp k)) y :=
  scheme_law_rest e e' (encPP k) (gpp k) (fun x => rfl) _ (norm_c hcard) y

/-- HCTR++ decryption. -/
theorem ppDec_gate_law {K : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k : HCTRppKey K 1) (e : (K × (Fin 1 → K × K)) ≃+ Vec 384)
    (e' : (Fin 1 → K × K) ≃+ Vec 256) (hcard : Fintype.card K = 2 ^ 128) (y : Vec 384) :
    gateProb (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0)
      (xorCircuit (oracleOf e (decPP k))) y = simonProb (bitFn e (gppDec k)) y :=
  scheme_law_rest e e' (decPP k) (gppDec k) (fun x => rfl) _ (norm_c hcard) y

/-! ## Reassembly of the expected-query bounds -/

/-- The circuit law of HCTR2 encryption. -/
noncomputable def hctr2Law {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k : HCTR2Key K 1) (e : (K × (Fin 1 → K)) ≃+ Vec 256) : Vec 256 → ℝ :=
  gateProb ket0 (xorCircuit (oracleOf e (encP k)))

/-- **HCTR2 at the gate level.** For every permutation with `Delta < 2n` and every bit
identification, one query is one oracle gate, the output of Simon's procedure with the circuit law
is the hidden subgroup, and the expected number of queries is at most `130`. -/
def Hctr2GateClaim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ∀ (π : Equiv.Perm K) (w : K) (k : HCTR2Key K 1), (⇑π = k.E) → k.lam = lamPoly 1 w →
    Function.Injective (fun S => k.X S 0) → HctrC.deltaMax π < 2 * 128 →
    ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
      oracleCount (xorCircuit (oracleOf e (encP k))) = 1 ∧
      GateSampling (hctr2Law k e) 128 {t | e.symm t ∈ S2 k} 130

theorem hctr2_gate_claim {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) : Hctr2GateClaim K hcard := by
  intro π w k hπ hlam hX hΔ e
  obtain ⟨o, s, ex, num, _⟩ := (U07V.hctr2_claim hcard).2.2 π w k hπ hlam hX hΔ e
  exact ⟨oracleCount_xorCircuit _,
    GateSampling.of_simon (e := e) (Enc := encP k) (g := HctrC.gp k) (fun x => rfl)
      ⟨o, s, ex.trans num⟩⟩

/-- The circuit law of CHCTR encryption. -/
noncomputable def chctrLaw {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k1 k2 : HCTR2Key K 2) (e : (K × (Fin 2 → K)) ≃+ Vec 384) : Vec 384 → ℝ :=
  gateProb ket0 (xorCircuit (oracleOf e (chctrEncP k1 k2)))

/-- **CHCTR at the gate level**, expected number of queries at most `258`. -/
def ChctrGateClaim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) (f : K → K) (_hf : Function.Injective f) : Prop :=
  ∀ (π1 π2 : Equiv.Perm K) (w1 w2 : K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
    w1 = f (π1 0) → w2 = f (π2 0) →
    k1.lam = lamPoly 2 w1 → k2.lam = lamPoly 2 w2 → (π1, π2) ∉ HctrC.badC (HctrG.WConc f) →
    (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
    ∀ e : (K × (Fin 2 → K)) ≃+ Vec 384,
      oracleCount (xorCircuit (oracleOf e (chctrEncP k1 k2))) = 1 ∧
      GateSampling (chctrLaw k1 k2 e) 256 {t | e.symm t ∈ SC k1 k2} 258

theorem chctr_gate_claim {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) {f : K → K} (hf : Function.Injective f) :
    ChctrGateClaim K hcard f hf := by
  intro π1 π2 w1 w2 k1 k2 h1 h2 hw1 hw2 hl1 hl2 hbad hX1 hX2 e
  obtain ⟨_, o, s, ex, _⟩ :=
    (U07V.chctr_claim hcard hf).2.2 π1 π2 w1 w2 k1 k2 h1 h2 hw1 hw2 hl1 hl2 hbad hX1 hX2 e
  exact ⟨oracleCount_xorCircuit _,
    GateSampling.of_simon (e := e) (Enc := chctrEncP k1 k2) (g := HctrC.gC k1 k2)
      (fun x => rfl) ⟨o, s, ex⟩⟩

/-- The circuit law of HCTR++ encryption on the retained `2n` bits. -/
noncomputable def ppLaw {K : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k : HCTRppKey K 1) (e : (K × (Fin 1 → K × K)) ≃+ Vec 384)
    (e' : (Fin 1 → K × K) ≃+ Vec 256) : Vec 384 → ℝ :=
  gateProb (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0)
    (xorCircuit (oracleOf e (encPP k)))

/-- The circuit law of HCTR++ decryption on the retained `2n` bits. -/
noncomputable def ppDecLaw {K : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]
    (k : HCTRppKey K 1) (e : (K × (Fin 1 → K × K)) ≃+ Vec 384)
    (e' : (Fin 1 → K × K) ≃+ Vec 256) : Vec 384 → ℝ :=
  gateProb (liftOutput (restProj e e') (((((2 : ℝ) ^ 64)⁻¹ : ℝ)) : ℂ) ket0)
    (xorCircuit (oracleOf e (decPP k)))

/-- **HCTR++ at the gate level**: at most `258` expected queries for encryption, at most `258` for
decryption, at most `258 + 258` together; one oracle gate per query. -/
def PPGateClaim (K F : Type) [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F]
    [CharP F 2] (ι : F ≃+ K × K) (M : HctrF.Model K F) (_hM : M.Good)
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 →
    ∀ (e : (K × (Fin 1 → K × K)) ≃+ Vec 384) (e' : (Fin 1 → K × K) ≃+ Vec 256),
      (oracleCount (xorCircuit (oracleOf e (encPP (keyOf ι M ω)))) = 1 ∧
        GateSampling (ppLaw (keyOf ι M ω) e e') 256 {t | e.symm t ∈ S1 (keyOf ι M ω)} 258) ∧
      (oracleCount (xorCircuit (oracleOf e (decPP (keyOf ι M ω)))) = 1 ∧
        GateSampling (ppDecLaw (keyOf ι M ω) e e') 256
          {t | e.symm t ∈ S1 (keyOf ι M ω).swap} 258) ∧
      lawExpected (ppLaw (keyOf ι M ω) e e') 256 +
        lawExpected (ppDecLaw (keyOf ι M ω) e e') 256 ≤ 258 + 258

theorem pp_gate_claim {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F]
    [CharP F 2] (ι : F ≃+ K × K) (M : HctrF.Model K F) (hM : M.Good)
    (hcard : Fintype.card K = 2 ^ 128) : PPGateClaim K F ι M hM hcard := by
  intro ω hω e e'
  obtain ⟨⟨o1, s1, ex1⟩, ⟨o2, s2, ex2⟩⟩ := (U07V.pp_claim ι M hM hcard).2.2.1 ω hω e
  have G1 : GateSampling (ppLaw (keyOf ι M ω) e e') 256 {t | e.symm t ∈ S1 (keyOf ι M ω)} 258 :=
    GateSampling.of_simon_rest (e := e) e' (Enc := encPP (keyOf ι M ω)) (g := gpp (keyOf ι M ω))
      (fun x => rfl) _ (norm_c hcard) ⟨o1, s1, ex1⟩
  have G2 : GateSampling (ppDecLaw (keyOf ι M ω) e e') 256
      {t | e.symm t ∈ S1 (keyOf ι M ω).swap} 258 :=
    GateSampling.of_simon_rest (e := e) e' (Enc := decPP (keyOf ι M ω))
      (g := gppDec (keyOf ι M ω)) (fun x => rfl) _ (norm_c hcard) ⟨o2, s2, ex2⟩
  exact ⟨⟨oracleCount_xorCircuit _, G1⟩, ⟨oracleCount_xorCircuit _, G2⟩,
    add_le_add G1.2.2 G2.2.2⟩

/-- **Theorem 1 at the gate level.** Under the hypotheses of `U07V.theorem1`, the expected number of
queries to the quantum oracle gate is at most `130` for HCTR2, `258` for CHCTR, and `258` for
encryption and `258` for decryption of HCTR++, where the sample law is the input marginal of the
circuit `xorCircuit f` and each query is one oracle gate. -/
theorem theorem1_gate_level (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) (f : K → K) (hf : Function.Injective f)
    (K' F : Type) [CommRing K'] [CharP K' 2] [Fintype K'] [DecidableEq K'] [Field F]
    [CharP F 2] (hcard' : Fintype.card K' = 2 ^ 128) (ι : F ≃+ K' × K')
    (M : HctrF.Model K' F) (hM : M.Good) :
    Hctr2GateClaim K hcard ∧ ChctrGateClaim K hcard f hf ∧ PPGateClaim K' F ι M hM hcard' :=
  ⟨hctr2_gate_claim hcard, chctr_gate_claim hcard hf, pp_gate_claim ι M hM hcard'⟩

/-! ## Non-vacuity and failing cases -/

/-- Over the field with `2^128` elements the HCTR2 and CHCTR gate-level statements hold, and the
hypotheses of the HCTR2 statement are met together by a permutation and a key. -/
theorem theorem1_gate_level_content :
    Hctr2GateClaim F128 card_F128 ∧ ChctrGateClaim F128 card_F128 id Function.injective_id ∧
    (∃ (π : Equiv.Perm F128) (w : F128) (k : HCTR2Key F128 1), (⇑π = k.E) ∧
      k.lam = lamPoly 1 w ∧ Function.Injective (fun S => k.X S 0) ∧
      HctrC.deltaMax π < 2 * 128 ∧ Nonempty ((F128 × (Fin 1 → F128)) ≃+ Vec 256) ∧
      (∃ s ∈ S2 k, s.2 0 ≠ 0)) :=
  ⟨hctr2_gate_claim card_F128, chctr_gate_claim card_F128 Function.injective_id,
    U07V.theorem1_content.2.1⟩

/-- Non-vacuity of the exact law: for one input bit, the identity output map and `c = 1`
satisfy the hypotheses, and the law is nonzero at a sample. -/
theorem gate_law_lift_content :
    ∃ (f : Vec 1 → Vec 1) (π : Vec 1 →+ Vec 1), Function.Surjective π ∧
      ‖(1 : ℂ)‖ ^ 2 * (Nat.card π.ker : ℝ) = 1 ∧
      gateProb (liftOutput π 1 ket0) (xorCircuit f) 1 =
        simonProb (fun x => π (f x + x)) 1 ∧
      gateProb (liftOutput π 1 ket0) (xorCircuit f) 1 ≠ 0 := by
  have hk : (AddMonoidHom.id (Vec 1)).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).2 Function.injective_id
  have hc : ‖(1 : ℂ)‖ ^ 2 * (Nat.card (AddMonoidHom.id (Vec 1)).ker : ℝ) = 1 := by simp [hk]
  refine ⟨fun _ => 0, AddMonoidHom.id (Vec 1), Function.surjective_id, hc,
    gate_law_lift _ _ Function.surjective_id 1 hc 1, ?_⟩
  have h : liftOutput (AddMonoidHom.id (Vec 1)) 1 (ket0 : St 1 1) = ket0 := by
    funext p; exact one_mul _
  rw [h]
  exact U07Y.gate_sample_orthogonal_content.2.2.1

/-- Failing case: without the controlled-not layer the circuit `simonCircuit f` samples `f`, not
`f + id`. For one bit and the zero oracle the sample `1` has probability zero, while the
law of `f + id` gives it a nonzero probability. -/
theorem simonCircuit_law_differs :
    ∃ (f : Vec 1 → Vec 1) (y : Vec 1),
      gateProb ket0 (simonCircuit f) y ≠ simonProb (fun x => f x + x) y := by
  refine ⟨fun _ => 0, 1, ?_⟩
  rw [gateProb_simon, ← gate_law_ket0]
  have hinv : ∀ s ∈ (⊤ : Submodule (ZMod 2) (Vec 1)), ∀ x : Vec 1,
      (fun _ : Vec 1 => (0 : Vec 1)) (x + s) = (fun _ : Vec 1 => (0 : Vec 1)) x := fun _ _ _ => rfl
  have hout : ¬ ∀ s ∈ (⊤ : Submodule (ZMod 2) (Vec 1)), s ⬝ᵥ (1 : Vec 1) = 0 := by
    intro h
    exact (by decide : ((1 : Vec 1) ⬝ᵥ 1 : ZMod 2) ≠ 0) (h 1 Submodule.mem_top)
  rw [simonProb_eq_zero (fun _ : Vec 1 => (0 : Vec 1)) ⊤ hinv 1 hout]
  exact Ne.symm U07Y.gate_sample_orthogonal_content.2.2.1

end U07M2
