import U12L16_Prime
import U12L16_Dual
import U12L16_Embed
import U12L16_Ident
/-! # Lemma 16 (Gaussian periods)

Let `p ≥ 5` be prime, `K = Q(ζ_p)`, `E = K^+`, `F ⊆ E` of degree `N_F`, `g` a primitive root modulo `p`,
`H` the subgroup of `(Z/pZ)^*` of index `N_F`, `f = |H| = (p - 1)/N_F`, and
`η_i = Σ_{h ∈ H} ζ^{g^i h}` for `0 ≤ i < N_F`.

* (a) The periods are a `Z`-basis of `O_F`, `Tr_{F/Q}(η_i η_j) = p δ_{ij} - f`, `|σ(η_i)| ≤ f` at every place.
* (b) `|Δ_F| = p^(N_F - 1)`, `c_F² = p^(1 - 1/N_F)/N_F ≤ p/N_F`, the basis dual to `(η_i)` for `Tr_{F/Q}` is
  `((η_i - f)/p)_i`, and `p D_F^{-1} ⊆ O_F`.
* (c) `𝔭 = p O_F + Σ_i (η_i - f) O_F` is the prime of `O_F` above `p`, with `O_F/𝔭 ≅ F_p`.
* (d) For `F' ⊂ F` in `E`, `(c_{F'}/c_F)² = [F : F'] p^(1/N_F - 1/N_{F'})` lies between `[F : F']/p` and
  `[F : F']`. -/
open Classical CycD NumberField

namespace U12L16

instance cyclotomicFieldIsCyclotomic (p : ℕ) [hp : Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  exact CyclotomicField.isCyclotomicExtension p ℚ

/-- `rootDiscr F / N = cF2 p N` from `|Δ_F| = p^(N-1)`. -/
theorem cF2_of_disc (p : ℕ) [hp : Fact p.Prime] (F : IntermediateField ℚ (CyclotomicField p ℚ)) (N : ℕ)
    (hN : Module.finrank ℚ F = N) (hN1 : 1 ≤ N)
    (hd : |NumberField.discr F| = (p : ℤ) ^ (Module.finrank ℚ F - 1)) :
    NumberField.rootDiscr F / N = cF2 p N := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hN] at hd
  unfold NumberField.rootDiscr cF2
  rw [hN, hd]
  have : ((((p : ℤ) ^ (N - 1) : ℤ)) : ℝ) = ((p : ℝ) ^ (N - 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  push_cast [Nat.cast_sub hN1]
  field_simp

/-- Lemma 16 with the discriminant formula assumed only for the subfields of `F`. -/
theorem lemma16_of_disc (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (ζ : CyclotomicField p ℚ) (hζ : IsPrimitiveRoot ζ p)
    (g : (ZMod p)ˣ) (hg : ∀ u, u ∈ Subgroup.zpowers g)
    (F : IntermediateField ℚ (CyclotomicField p ℚ)) (hFE : F ≤ Eplus p)
    (hdiscF : ∀ F' : IntermediateField ℚ (CyclotomicField p ℚ), F' ≤ F →
      |NumberField.discr F'| = (p : ℤ) ^ (Module.finrank ℚ F' - 1))
    (H : Subgroup (ZMod p)ˣ) (hH : H.index = Module.finrank ℚ F) :
    Nat.card H * Module.finrank ℚ F = p - 1 ∧
    (∃ η : Fin (Module.finrank ℚ F) → 𝓞 F,
      (∀ i, (((η i : 𝓞 F) : F) : CyclotomicField p ℚ) = eta p ζ g H i) ∧
      (∃ B : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F), ∀ i, B i = η i) ∧
      (∀ i j, Algebra.trace ℚ F (((η i : 𝓞 F) : F) * ((η j : 𝓞 F) : F)) =
        (if i = j then (p : ℚ) else 0) - (Nat.card H : ℚ)) ∧
      (∀ (σ : F →+* ℂ) i, ‖σ ((η i : 𝓞 F) : F)‖ ≤ (Nat.card H : ℝ)) ∧
      (∀ i j, Algebra.trace ℚ F (((η i : 𝓞 F) : F) *
        (((p : ℚ)⁻¹) • (((η j : 𝓞 F) : F) - (Nat.card H : ℚ) • (1 : F)))) = if i = j then 1 else 0) ∧
      (Ideal.span (insert (p : 𝓞 F) (Set.range fun i => η i - ((Nat.card H : ℤ) : 𝓞 F)))).IsMaximal ∧
      Nonempty ((𝓞 F ⧸ Ideal.span (insert (p : 𝓞 F) (Set.range fun i => η i - ((Nat.card H : ℤ) : 𝓞 F))))
        ≃+* ZMod p) ∧
      (∀ Q : Ideal (𝓞 F), Q.IsPrime → (p : 𝓞 F) ∈ Q →
        Q = Ideal.span (insert (p : 𝓞 F) (Set.range fun i => η i - ((Nat.card H : ℤ) : 𝓞 F))))) ∧
    |NumberField.discr F| = (p : ℤ) ^ (Module.finrank ℚ F - 1) ∧
    NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ) = cF2 p (Module.finrank ℚ F) ∧
    cF2 p (Module.finrank ℚ F) ≤ (p : ℝ) / (Module.finrank ℚ F : ℝ) ∧
    (∀ x : F, (∀ y : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F (x * (y : F)) = n) →
      ∃ z : 𝓞 F, (p : F) * x = (z : F)) ∧
    (∀ F' : IntermediateField ℚ (CyclotomicField p ℚ), F' ≤ F →
      (NumberField.rootDiscr F' / (Module.finrank ℚ F' : ℝ)) / (NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ)) =
        ((Module.finrank ℚ F : ℝ) / (Module.finrank ℚ F' : ℝ)) *
          (p : ℝ) ^ (1 / (Module.finrank ℚ F : ℝ) - 1 / (Module.finrank ℚ F' : ℝ)) ∧
      ((Module.finrank ℚ F : ℝ) / (Module.finrank ℚ F' : ℝ)) / p ≤
        (NumberField.rootDiscr F' / (Module.finrank ℚ F' : ℝ)) / (NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ)) ∧
      (NumberField.rootDiscr F' / (Module.finrank ℚ F' : ℝ)) / (NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ)) ≤
        (Module.finrank ℚ F : ℝ) / (Module.finrank ℚ F' : ℝ)) := by
  have hFH := Ffix_eq p F H hH
  have hm1 := neg_one_mem p F H hH hFE
  subst hFH
  have hd : PeriodData p g H (Module.finrank ℚ (Ffix p (K := CyclotomicField p ℚ) H)) := ⟨hg, hH, hm1⟩
  set N := Module.finrank ℚ (Ffix p (K := CyclotomicField p ℚ) H) with hN
  have hf := card_mul_N p g H N hd
  have hN1 := N_pos p g H N hd
  have hdisc : |NumberField.discr (Ffix p (K := CyclotomicField p ℚ) H)| = (p : ℤ) ^ (N - 1) :=
    hdiscF _ le_rfl
  obtain ⟨B, hB⟩ := etaO_basis p ζ hζ g H N hd hdisc
  obtain ⟨hmax, hequiv, huniq⟩ := prime_over_p p ζ hζ g H N B hB
  refine ⟨hf, ⟨fun i => etaO p ζ hζ g H i, fun i => rfl, ⟨B, hB⟩, ?_, ?_, ?_, hmax, hequiv, huniq⟩, hdisc, ?_, ?_, ?_, ?_⟩
  · intro i j
    have := trace_etaF p ζ hζ g H N hd i j
    change Algebra.trace ℚ _ (etaF p ζ hζ g H i * etaF p ζ hζ g H j) = _
    rw [this]
    simp [gramP, J, Matrix.one_apply]
  · intro σ i
    exact norm_etaF_le p ζ hζ g H i σ
  · intro i j
    exact trace_etaF_dualF p ζ hζ g H N hd i j
  · exact cF2_of_disc p _ N rfl hN1 hdisc
  · exact cF2_le p N hp.out.one_le hN1
  · intro x hx
    exact p_dual_subset p ζ hζ g H N hd B hB x hx
  · intro F' hF'
    have hdvd : Module.finrank ℚ F' ∣ N := IntermediateField.finrank_dvd_of_le_right hF'
    have hN1' : 1 ≤ Module.finrank ℚ F' := Module.finrank_pos
    rw [cF2_of_disc p F' _ rfl hN1' (hdiscF F' hF'), cF2_of_disc p _ N rfl hN1 hdisc]
    exact ⟨cF2_ratio p N _ hp.out.one_le hN1 hN1', cF2_ratio_bounds p N _ hp.out.one_le hN1 hN1' hdvd⟩


/-- **Lemma 16 (Gaussian periods).** -/
theorem lemma16_full (hcd : CondDiscFormula) (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (ζ : CyclotomicField p ℚ) (hζ : IsPrimitiveRoot ζ p)
    (g : (ZMod p)ˣ) (hg : ∀ u, u ∈ Subgroup.zpowers g)
    (F : IntermediateField ℚ (CyclotomicField p ℚ)) (hFE : F ≤ Eplus p)
    (H : Subgroup (ZMod p)ˣ) (hH : H.index = Module.finrank ℚ F) :
    Nat.card H * Module.finrank ℚ F = p - 1 ∧
    (∃ η : Fin (Module.finrank ℚ F) → 𝓞 F,
      (∀ i, (((η i : 𝓞 F) : F) : CyclotomicField p ℚ) = eta p ζ g H i) ∧
      (∃ B : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F), ∀ i, B i = η i) ∧
      (∀ i j, Algebra.trace ℚ F (((η i : 𝓞 F) : F) * ((η j : 𝓞 F) : F)) =
        (if i = j then (p : ℚ) else 0) - (Nat.card H : ℚ)) ∧
      (∀ (σ : F →+* ℂ) i, ‖σ ((η i : 𝓞 F) : F)‖ ≤ (Nat.card H : ℝ)) ∧
      (∀ i j, Algebra.trace ℚ F (((η i : 𝓞 F) : F) *
        (((p : ℚ)⁻¹) • (((η j : 𝓞 F) : F) - (Nat.card H : ℚ) • (1 : F)))) = if i = j then 1 else 0) ∧
      (Ideal.span (insert (p : 𝓞 F) (Set.range fun i => η i - ((Nat.card H : ℤ) : 𝓞 F)))).IsMaximal ∧
      Nonempty ((𝓞 F ⧸ Ideal.span (insert (p : 𝓞 F) (Set.range fun i => η i - ((Nat.card H : ℤ) : 𝓞 F))))
        ≃+* ZMod p) ∧
      (∀ Q : Ideal (𝓞 F), Q.IsPrime → (p : 𝓞 F) ∈ Q →
        Q = Ideal.span (insert (p : 𝓞 F) (Set.range fun i => η i - ((Nat.card H : ℤ) : 𝓞 F))))) ∧
    |NumberField.discr F| = (p : ℤ) ^ (Module.finrank ℚ F - 1) ∧
    NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ) = cF2 p (Module.finrank ℚ F) ∧
    cF2 p (Module.finrank ℚ F) ≤ (p : ℝ) / (Module.finrank ℚ F : ℝ) ∧
    (∀ x : F, (∀ y : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F (x * (y : F)) = n) →
      ∃ z : 𝓞 F, (p : F) * x = (z : F)) ∧
    (∀ F' : IntermediateField ℚ (CyclotomicField p ℚ), F' ≤ F →
      (NumberField.rootDiscr F' / (Module.finrank ℚ F' : ℝ)) / (NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ)) =
        ((Module.finrank ℚ F : ℝ) / (Module.finrank ℚ F' : ℝ)) *
          (p : ℝ) ^ (1 / (Module.finrank ℚ F : ℝ) - 1 / (Module.finrank ℚ F' : ℝ)) ∧
      ((Module.finrank ℚ F : ℝ) / (Module.finrank ℚ F' : ℝ)) / p ≤
        (NumberField.rootDiscr F' / (Module.finrank ℚ F' : ℝ)) / (NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ)) ∧
      (NumberField.rootDiscr F' / (Module.finrank ℚ F' : ℝ)) / (NumberField.rootDiscr F / (Module.finrank ℚ F : ℝ)) ≤
        (Module.finrank ℚ F : ℝ) / (Module.finrank ℚ F' : ℝ)) := by
  exact lemma16_of_disc p hp5 ζ hζ g hg F hFE (fun F' _ => hcd p F') H hH


end U12L16
