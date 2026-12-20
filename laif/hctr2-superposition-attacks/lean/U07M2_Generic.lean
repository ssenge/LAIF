import U07Y_Main

/-!
# The exact output law of the oracle circuit with a lifted initial state

For an oracle `f` on `D` bits and an additive surjection `π` from the `D` output qubits onto `m`
retained bits, the initial state that is `c` times the zero state of the retained bits, pulled back
along `π`, is uniform with amplitude `c` on the cosets of the kernel of `π`.
When `‖c‖² · |ker π| = 1` the state has norm one, and the input marginal of the circuit with the
controlled-not layer equals the Simon sampling law of the map `x ↦ π (f x + x)`.
-/

open SimonHCTR.Simon Targets Targets.Circuit U07Y

namespace U07M2

variable {D m : ℕ}

/-- Every fibre of a surjective additive map has as many elements as the kernel. -/
theorem card_fibre (π : Vec D →+ Vec m) (w : Vec m) (hw : ∃ z0, π z0 = w) :
    (Finset.univ.filter (fun z => π z = w)).card = Nat.card π.ker := by
  obtain ⟨z0, hz0⟩ := hw
  have e : π.ker ≃ {z // π z = w} :=
    Equiv.subtypeEquiv (Equiv.addRight z0) (by
      intro a
      simp [AddMonoidHom.mem_ker, map_add, hz0])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Exact law.** The input marginal of the oracle circuit with the controlled-not layer, started
from the lifted state, equals the Simon sampling law of `x ↦ π (f x + x)`. -/
theorem gate_law_lift (f : Vec D → Vec D) (π : Vec D →+ Vec m) (hπ : Function.Surjective π)
    (c : ℂ) (hc : ‖c‖ ^ 2 * (Nat.card π.ker : ℝ) = 1) (y : Vec D) :
    gateProb (liftOutput π c ket0) (xorCircuit f) y =
      simonProb (fun x => π (f x + x)) y := by
  rw [← gateProb_simon]
  unfold gateProb
  rw [run_xorCircuit, simon_lift]
  simp only [liftOutput, norm_mul, mul_pow]
  set Φ := run (simonCircuit fun x => π (f x + x)) (ket0 : St D m) with hΦ
  rw [← Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun z => π z) (fun z => ‖Φ (y, π z)‖ ^ 2)]
  have h1 : ∀ w : Vec m, ∑ z ∈ Finset.univ.filter (fun z => π z = w), ‖Φ (y, π z)‖ ^ 2 =
      (Nat.card π.ker : ℝ) * ‖Φ (y, w)‖ ^ 2 := by
    intro w
    rw [Finset.sum_congr rfl (g := fun _ => ‖Φ (y, w)‖ ^ 2) (by
      intro z hz
      rw [(Finset.mem_filter.1 hz).2]), Finset.sum_const, card_fibre π w (hπ w), nsmul_eq_mul]
  simp only [h1]
  rw [← Finset.mul_sum, ← mul_assoc, hc, one_mul]

/-- The case of the identity output map and the zero initial state. -/
theorem gate_law_ket0 (f : Vec D → Vec D) (y : Vec D) :
    gateProb ket0 (xorCircuit f) y = simonProb (fun x => f x + x) y := by
  have h : liftOutput (AddMonoidHom.id (Vec D)) 1 ket0 = (ket0 : St D D) := by
    funext p
    exact one_mul _
  have hk : (AddMonoidHom.id (Vec D)).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).2 Function.injective_id
  have := gate_law_lift f (AddMonoidHom.id (Vec D)) Function.surjective_id 1 (by
    simp [hk]) y
  rwa [h] at this

/-- The circuit `xorCircuit f` has exactly one oracle gate. -/
theorem oracleCount_xorCircuit (f : Vec D → Vec D) : oracleCount (xorCircuit f) = 1 := by
  simp [oracleCount, xorCircuit, hadLayer, cnotLayer, List.filter_append, List.filter_map, Function.comp_def]

end U07M2
