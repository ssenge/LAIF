import CycB
open Polynomial

/-!
# Lemma 9: a prime of small norm in `O_E`, `E = Q(ζ_c)^+`

For `c ≥ 3` and a root `a` of `Φ_c` in `F_ℓ`, put `α = a + a^{-1}`. The ideal `𝔭 = (ℓ, θ_1 - α)` of
`O_E = Z[θ_1]` is maximal with residue field `F_ℓ` (so of norm `ℓ`). If `ℓ ≡ 1 mod c` is prime, such an `a`
of exact order `c` exists. Linnik's theorem [3, 4] is the named hypothesis `CycB.LinnikLeastPrime`; it gives
`ℓ ≤ C c^L` for the least such prime, found by increasing search. For `c = p^b` the element `a = 1` is a root of
`Φ_c` modulo `p`, which gives the totally ramified prime of norm `p`.
-/

namespace U12L9

open CycB

/-- The ring map `Z[ζ_c] → F_ℓ` sending `ζ` to a root `a` of `Φ_c` modulo `ℓ`. -/
noncomputable def evalRoot (c ℓ : ℕ) (a : ZMod ℓ) (ha : (cyclotomic c (ZMod ℓ)).IsRoot a) :
    Zc c →+* ZMod ℓ :=
  AdjoinRoot.lift (Int.castRingHom (ZMod ℓ)) a (by
    rw [← eval_map, map_cyclotomic]
    exact ha)

lemma evalRoot_root (c ℓ : ℕ) (a : ZMod ℓ) (ha : (cyclotomic c (ZMod ℓ)).IsRoot a) :
    evalRoot c ℓ a ha (AdjoinRoot.root _) = a := by
  unfold evalRoot; simp

/-- `θ_1 ↦ a + a^{c-1}`. -/
lemma evalRoot_theta1 (c ℓ : ℕ) (a : ZMod ℓ) (ha : (cyclotomic c (ZMod ℓ)).IsRoot a) :
    evalRoot c ℓ a ha (theta1 c) = a + a ^ (c - 1) := by
  unfold theta1
  rw [map_add, map_pow, evalRoot_root]

/-- The element `θ_1` of `O_E`. -/
noncomputable def thetaE (c : ℕ) : OE c := ⟨theta1 c, Subring.subset_closure rfl⟩

/-- The integer representative of `α = a + a^{c-1}`. -/
def alphaInt (c ℓ : ℕ) (a : ZMod ℓ) : ℤ := ((a + a ^ (c - 1) : ZMod ℓ).val : ℤ)

/-- The ideal `(ℓ, θ_1 - α)` of `O_E`. -/
noncomputable def primeIdeal (c ℓ : ℕ) (a : ZMod ℓ) : Ideal (OE c) :=
  Ideal.span {(ℓ : OE c), thetaE c - (alphaInt c ℓ a : OE c)}

/-- The restriction to `O_E` of the evaluation map. -/
noncomputable def psi (c ℓ : ℕ) (a : ZMod ℓ) (ha : (cyclotomic c (ZMod ℓ)).IsRoot a) :
    OE c →+* ZMod ℓ := (evalRoot c ℓ a ha).comp (OE c).subtype

lemma psi_theta (c ℓ : ℕ) [NeZero ℓ] (a : ZMod ℓ) (ha : (cyclotomic c (ZMod ℓ)).IsRoot a) :
    psi c ℓ a ha (thetaE c) = ((alphaInt c ℓ a : ℤ) : ZMod ℓ) := by
  simp only [psi, RingHom.comp_apply, Subring.subtype_apply, thetaE]
  rw [evalRoot_theta1, alphaInt]
  simp

/-- Every element of `O_E` is congruent to an integer modulo `(θ_1 - α)`. -/
lemma exists_int_sub (c ℓ : ℕ) (a : ZMod ℓ) (x : OE c) :
    ∃ n : ℤ, ∃ u : OE c, x - (n : OE c) = u * (thetaE c - (alphaInt c ℓ a : OE c)) := by
  obtain ⟨x, hx⟩ := x
  have key : ∃ n : ℤ, ∃ u : Zc c, u ∈ OE c ∧
      x - (n : Zc c) = u * (theta1 c - (alphaInt c ℓ a : Zc c)) := by
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨alphaInt c ℓ a, 1, one_mem _, by ring⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | one => exact ⟨1, 0, zero_mem _, by simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨n, u, hu, h1⟩ := ihx
      obtain ⟨m, v, hv, h2⟩ := ihy
      exact ⟨n + m, u + v, add_mem hu hv, by push_cast; linear_combination h1 + h2⟩
    | neg x hx ih =>
      obtain ⟨n, u, hu, h1⟩ := ih
      exact ⟨-n, -u, neg_mem hu, by push_cast; linear_combination -h1⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨n, u, hu, h1⟩ := ihx
      obtain ⟨m, v, hv, h2⟩ := ihy
      refine ⟨n * m, u * y + n * v, add_mem (mul_mem hu hy) (mul_mem (intCast_mem _ _) hv), ?_⟩
      push_cast
      linear_combination y * h1 + (n : Zc c) * h2
  obtain ⟨n, u, hu, h⟩ := key
  exact ⟨n, ⟨u, hu⟩, Subtype.ext (by simpa [thetaE] using h)⟩

/-- The ideal `(ℓ, θ_1 - α)` is the kernel of the evaluation map. -/
theorem primeIdeal_eq_ker (c ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ)
    (ha : (cyclotomic c (ZMod ℓ)).IsRoot a) :
    primeIdeal c ℓ a = RingHom.ker (psi c ℓ a ha) := by
  apply le_antisymm
  · unfold primeIdeal
    rw [Ideal.span_le]
    intro y hy
    rcases hy with rfl | rfl
    · simp
    · simp [RingHom.mem_ker, psi_theta]
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨n, u, h⟩ := exists_int_sub c ℓ a x
    have hmem : x - (n : OE c) ∈ primeIdeal c ℓ a := by
      rw [h]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have hn : ((n : ℤ) : ZMod ℓ) = 0 := by
      have h0 : psi c ℓ a ha (x - (n : OE c)) = 0 := by
        rw [h, map_mul, map_sub, psi_theta, map_intCast, sub_self, mul_zero]
      rw [map_sub, hx, map_intCast] at h0
      simpa using h0
    have hl : (ℓ : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n ℓ).mp hn
    obtain ⟨k, rfl⟩ := hl
    have hnm : ((ℓ * k : ℤ) : OE c) ∈ primeIdeal c ℓ a := by
      push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have := Ideal.sub_mem _ hmem (Ideal.neg_mem_iff _ |>.mpr hnm)
    simpa using Ideal.add_mem _ hmem hnm

/-- **Lemma 9, explicit form.** For a root `a` of `Φ_c` modulo a prime `ℓ`, the ideal `(ℓ, θ_1 - α)` of `O_E`
(`α = a + a^{-1}`) is maximal and `O_E/𝔭 ≅ F_ℓ`; in particular `𝔭` has norm `ℓ`. -/
theorem lemma9_explicit (c ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ)
    (ha : (cyclotomic c (ZMod ℓ)).IsRoot a) :
    (primeIdeal c ℓ a).IsMaximal ∧ Nonempty ((OE c ⧸ primeIdeal c ℓ a) ≃+* ZMod ℓ) ∧
      Nat.card (OE c ⧸ primeIdeal c ℓ a) = ℓ := by
  have hsurj : Function.Surjective (psi c ℓ a ha) := by
    intro z
    refine ⟨((z.val : ℤ) : OE c), ?_⟩
    simp
  rw [primeIdeal_eq_ker c ℓ a ha]
  have e := RingHom.quotientKerEquivOfSurjective hsurj
  refine ⟨RingHom.ker_isMaximal_of_surjective _ hsurj, ⟨e⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- A root of `Φ_c` modulo `ℓ`: an element of exact order `c`. -/
lemma isRoot_of_isPrimitiveRoot (c ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ) (hc : (c : ZMod ℓ) ≠ 0)
    (ha : IsPrimitiveRoot a c) : (cyclotomic c (ZMod ℓ)).IsRoot a := by
  haveI : NeZero (c : ZMod ℓ) := ⟨hc⟩
  exact (isRoot_cyclotomic_iff).mpr ha

/-- Primes `ℓ ≡ 1 mod c` do not divide `c`. -/
lemma natCast_ne_zero_of_modEq (c ℓ : ℕ) (hℓ : ℓ.Prime) (hc : 1 ≤ c) (hmod : ℓ ≡ 1 [MOD c]) :
    (c : ZMod ℓ) ≠ 0 := by
  have hdvd : c ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hlt : ℓ ≤ c := Nat.le_of_dvd (by omega) h
  have : c ≤ ℓ - 1 := Nat.le_of_dvd (by have := hℓ.two_le; omega) hdvd
  have := hℓ.two_le; omega

/-- The prime `ℓ ≡ 1 mod c` with a primitive `c`-th root of unity: existence of the data of the search. -/
lemma exists_primitive (c ℓ : ℕ) (hℓ : ℓ.Prime) (hc : 1 ≤ c) (hmod : ℓ ≡ 1 [MOD c]) :
    ∃ a : ℕ, IsPrimitiveRoot (a : ZMod ℓ) c := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hdvd : c ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
  obtain ⟨a, ha⟩ := exists_order_eq c ℓ hdvd
  exact ⟨a.val, by simpa using ha⟩

/-- **Lemma 9 (a prime of small norm), deterministic search form.** Assume Linnik's theorem with constants
`C, L`. For every `c ≥ 3`, let `ℓ` be the least prime with `ℓ ≡ 1 mod c` (found by increasing search, no smaller
integer qualifies) and `a` the least residue of exact order `c` in `F_ℓ`. Then `ℓ ≤ C c^L`, `a < ℓ`, and
`𝔭 = (ℓ, θ_1 - (a + a^{-1}))` is a maximal ideal of `O_E` with `O_E/𝔭 ≅ F_ℓ`, of norm `ℓ`. The search examines at
most `ℓ + a ≤ 2 C c^L` candidates. -/
theorem lemma9 (C L : ℕ) (hLin : LinnikLeastPrime C L) (c : ℕ) (hc : 3 ≤ c) :
    ∃ ℓ : ℕ, ∃ hℓ : ℓ.Prime, ℓ ≤ C * c ^ L ∧ ℓ ≡ 1 [MOD c] ∧
      (∀ m < ℓ, ¬ (m.Prime ∧ m ≡ 1 [MOD c])) ∧
      ∃ a : ℕ, a < ℓ ∧ IsPrimitiveRoot (a : ZMod ℓ) c ∧
        (∀ b < a, ¬ IsPrimitiveRoot (b : ZMod ℓ) c) ∧
        ℓ + a ≤ 2 * (C * c ^ L) ∧
        (primeIdeal c ℓ (a : ZMod ℓ)).IsMaximal ∧
        Nonempty ((OE c ⧸ primeIdeal c ℓ (a : ZMod ℓ)) ≃+* ZMod ℓ) ∧
        Nat.card (OE c ⧸ primeIdeal c ℓ (a : ZMod ℓ)) = ℓ := by
  classical
  have hex : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≡ 1 [MOD c] := by
    obtain ⟨ℓ, h1, h2, _⟩ := hLin c (by omega)
    exact ⟨ℓ, h1, h2⟩
  let ℓ := Nat.find hex
  obtain ⟨hℓ, hmod⟩ : ℓ.Prime ∧ ℓ ≡ 1 [MOD c] := Nat.find_spec hex
  have hle : ℓ ≤ C * c ^ L := by
    obtain ⟨ℓ', h1, h2, h3⟩ := hLin c (by omega)
    exact (Nat.find_min' hex ⟨h1, h2⟩).trans h3
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hcne := natCast_ne_zero_of_modEq c ℓ hℓ (by omega) hmod
  have hexa : ∃ a : ℕ, IsPrimitiveRoot (a : ZMod ℓ) c := exists_primitive c ℓ hℓ (by omega) hmod
  let a := Nat.find hexa
  have ha : IsPrimitiveRoot (a : ZMod ℓ) c := Nat.find_spec hexa
  have hal : a < ℓ := by
    by_contra hge
    push_neg at hge
    obtain ⟨b, hb⟩ : ∃ b : ℕ, b < ℓ ∧ (b : ZMod ℓ) = (a : ZMod ℓ) :=
      ⟨a % ℓ, Nat.mod_lt _ hℓ.pos, by simp⟩
    have := Nat.find_min' hexa (m := b) (by rw [hb.2]; exact ha)
    omega
  have hlt : a ≤ ℓ := hal.le
  have hroot := isRoot_of_isPrimitiveRoot c ℓ (a : ZMod ℓ) hcne ha
  obtain ⟨h1, h2, h3⟩ := lemma9_explicit c ℓ (a : ZMod ℓ) hroot
  refine ⟨ℓ, hℓ, hle, hmod, fun m hm hm' => Nat.find_min hex hm hm', a, hal, ha,
    fun b hb => Nat.find_min hexa hb, by omega, h1, h2, h3⟩

/-- **Lemma 9, prime-power conductor.** For `c = p^b ≥ 3`, `a = 1` is a root of `Φ_c` modulo `p`; the ideal
`(p, θ_1 - 2)` of `O_E` is maximal with `O_E/𝔭 ≅ F_p`, of norm `p`. -/
theorem lemma9_primePow (p b : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hc : 3 ≤ p ^ b) :
    (primeIdeal (p ^ b) p (1 : ZMod p)).IsMaximal ∧
      Nonempty ((OE (p ^ b) ⧸ primeIdeal (p ^ b) p (1 : ZMod p)) ≃+* ZMod p) ∧
      Nat.card (OE (p ^ b) ⧸ primeIdeal (p ^ b) p (1 : ZMod p)) = p ∧
      alphaInt (p ^ b) p (1 : ZMod p) = (2 : ZMod p).val := by
  have hroot : (cyclotomic (p ^ b) (ZMod p)).IsRoot (1 : ZMod p) := by
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have := eval_one_cyclotomic_prime_pow (R := ZMod p) (p := p) k
    show eval 1 _ = 0
    rw [this]; simp
  refine ⟨(lemma9_explicit _ p 1 hroot).1, (lemma9_explicit _ p 1 hroot).2.1,
    (lemma9_explicit _ p 1 hroot).2.2, ?_⟩
  simp [alphaInt, one_add_one_eq_two]

/-! ## Non-vacuity -/

/-- Linnik's bound holds for all small conductors with `C = 3`, `L = 2`: the hypothesis is consistent
with every case that can be checked. -/
theorem linnik_small : ∀ c : ℕ, 1 ≤ c → c ≤ 12 →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≡ 1 [MOD c] ∧ ℓ ≤ 3 * c ^ 2 := by
  have h : ∀ c ∈ Finset.Icc 1 12, ∃ ℓ ∈ Finset.range (3 * c ^ 2 + 1),
      ℓ.Prime ∧ ℓ % c = 1 % c := by decide +kernel
  intro c h1 h2
  obtain ⟨ℓ, hl, hp, hm⟩ := h c (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  exact ⟨ℓ, hp, hm, by simpa [Nat.lt_succ_iff] using hl⟩

/-- Instance of `lemma9_explicit`: `c = 3`, `ℓ = 7`, `a = 2`, `𝔭 = (7, θ_1 - 6)` has norm 7. -/
theorem lemma9_instance : ∃ I : Ideal (OE 3), I.IsMaximal ∧ Nat.card (OE 3 ⧸ I) = 7 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hroot : (cyclotomic 3 (ZMod 7)).IsRoot (2 : ZMod 7) := by
    rw [IsRoot, cyclotomic_prime]
    simp [Finset.sum_range_succ]
    change (1 + 2 + 2 ^ 2 : ZMod 7) = 0
    decide +revert
  have := lemma9_explicit 3 7 2 hroot
  exact ⟨_, this.1, this.2.2⟩

/-- Instance of the prime-power case: `c = 9`, `p = 3`. -/
theorem lemma9_primePow_instance :
    ∃ I : Ideal (OE (3 ^ 2)), I.IsMaximal ∧ Nat.card (OE (3 ^ 2) ⧸ I) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := lemma9_primePow 3 2 (by norm_num) (by norm_num)
  exact ⟨_, this.1, this.2.2.1⟩

/-- Without Linnik's theorem the size bound can fail: for `C = 1`, `L = 0` no prime `ℓ ≡ 1 mod 3` satisfies
`ℓ ≤ C c^L`, so that pair of constants is not admissible. -/
theorem linnik_fails_small : ¬ LinnikLeastPrime 1 0 := by
  intro h
  obtain ⟨ℓ, hp, hmod, hle⟩ := h 3 (by norm_num)
  have h2 := hp.two_le
  have h1 : ℓ ≤ 1 := by simpa using hle
  omega

/-- The conclusion of Lemma 9 (a prime `ℓ ≡ 1 mod c` with `ℓ ≤ C c^L`) fails for `C = 1`, `L = 0`. -/
theorem lemma9_conclusion_fails :
    ¬ ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ 1 * 3 ^ 0 ∧ ℓ ≡ 1 [MOD 3] := by
  rintro ⟨ℓ, hp, hle, _⟩
  have := hp.two_le
  simp at hle
  omega

end U12L9
