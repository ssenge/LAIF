import Mathlib
import MlweI
import U11T7_CRT

/-!
# A concrete algebra for Lemma 8 and Theorem 7

The residue field is `ZMod q`, the slot group is the Galois group `(ZMod c)ˣ`, the torus is the
product of `φ(c)` copies of the cyclic group `ZMod (q L)` (the circle `ℝ/ℤ` discretized to
`q L` points, with `x ↦ x/q` realized by `x ↦ L x`), and the noise law of rate `α` is the product
over the slots of the discrete Gaussian weights `exp(-π (x/(α q L))²)` on the centred
representatives, normalized.
-/

open Real MlweC MlweE MlweH MlweI

namespace U11T7

/-- The one-slot noise weight (unnormalized): a Gaussian in the centred representative. -/
noncomputable def gw (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : ℝ :=
  Real.exp (-(Real.pi) * (((x.valMinAbs : ℤ) : ℝ) / s) ^ 2)

lemma gw_pos (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : 0 < gw n s x := Real.exp_pos _

/-- The normalized one-slot law. -/
noncomputable def g1 (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : ℝ :=
  gw n s x / ∑ y, gw n s y

lemma sum_gw_pos (n : ℕ) [NeZero n] (s : ℝ) : 0 < ∑ y : ZMod n, gw n s y :=
  Finset.sum_pos (fun y _ => gw_pos n s y) Finset.univ_nonempty

lemma g1_pos (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : 0 < g1 n s x :=
  div_pos (gw_pos n s x) (sum_gw_pos n s)

lemma sum_g1 (n : ℕ) [NeZero n] (s : ℝ) : ∑ x : ZMod n, g1 n s x = 1 := by
  unfold g1
  rw [← Finset.sum_div]
  exact div_self (sum_gw_pos n s).ne'

/-- The product law over the slots. -/
noncomputable def prodLaw (U : Type) [Fintype U] (n : ℕ) [NeZero n] (s : ℝ) (f : U → ZMod n) : ℝ :=
  ∏ u, g1 n s (f u)

lemma sum_prodLaw (U : Type) [Fintype U] [DecidableEq U] (n : ℕ) [NeZero n] (s : ℝ) :
    ∑ f : U → ZMod n, prodLaw U n s f = 1 := by
  unfold prodLaw
  have := Finset.prod_univ_sum (fun (_ : U) => (Finset.univ : Finset (ZMod n)))
    (fun _ x => g1 n s x)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [sum_g1]

/-- The embedding `ZMod q →+ ZMod (q L)`, `x ↦ L x`, the image of `x/q`. -/
noncomputable def embed (q L : ℕ) : ZMod q →+ ZMod (q * L) :=
  ZMod.lift q ⟨(Int.castAddHom (ZMod (q * L))).comp
      (AddMonoidHom.mulRight (L : ℤ)), by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, Int.coe_castAddHom]
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_mul]
    exact ZMod.natCast_self _⟩

lemma embed_cast (q L : ℕ) (n : ℤ) : embed q L (n : ZMod q) = (n : ZMod (q * L)) * L := by
  simp [embed]

/-- The concrete algebra: residue field `ZMod (pr q)`, slot group `(ZMod c)ˣ`... for the
interface of `Alg8`, the slot group is the cyclic group of `Ufam`; here the Galois group is used. -/
noncomputable def algC (Lr : ℕ) (hL : 0 < Lr) (c q : ℕ) : Alg8 c q :=
  haveI : NeZero (pr q * Lr) := ⟨Nat.mul_ne_zero (pr_fact q).out.ne_zero hL.ne'⟩
  { F := ZMod (pr q)
    U := Ufam c
    T := Ufam c → ZMod (pr q * Lr)
    he := fun hc => ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, card_Ufam]
      have := two_le_totient hc
      omega)⟩
    hF := fun hq => by
      rw [ZMod.card]; unfold pr; simp [hq]
    σ := fun t => σEquiv t
    ι := AddMonoidHom.compLeft (embed (pr q) Lr) _
    hσ := fun t x => rfl
    ν := fun α => prodLaw (Ufam c) (pr q * Lr) (α * (pr q * Lr))
    hν0 := fun α x => Finset.prod_nonneg fun u _ => (g1_pos _ _ _).le
    hνpos := fun α x => Finset.prod_pos fun u _ => g1_pos _ _ _
    hν1 := fun α => sum_prodLaw _ _ _
    hνσ := fun α t x => by
      unfold prodLaw
      exact Fintype.prod_equiv (Equiv.mulLeft t⁻¹) _ _ (fun u => rfl) }

end U11T7

namespace U11T7

/-- The data of the concrete algebra, with a given output predicate. -/
noncomputable def dataC (Lr : ℕ) (hL : 0 < Lr) (OutW : ℕ → ℕ → ℝ → ℝ → Prop) : Data8 where
  A := algC Lr hL
  DG := fun c k q m α x => (Fintype.card (Fin k → (algC Lr hL c q).U → (algC Lr hL c q).F) : ℝ)⁻¹ *
    wSmp ((algC Lr hL c q).ν α) x.2
  Y := fun _ _ => 1
  OutW := OutW

/-- The slot group of the concrete algebra is the Galois group `(ZMod c)ˣ` up to a bijection:
both have `φ(c)` elements. -/
theorem slotGroup_equiv_galois (c : ℕ) (hc : 0 < c) :
    Nonempty (MlweI.Ufam c ≃ (ZMod c)ˣ) := by
  haveI : NeZero c := ⟨hc.ne'⟩
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [MlweI.card_Ufam, ZMod.card_units_eq_totient]
  exact max_eq_left (Nat.totient_pos.2 hc)

/-- **Theorem 7 over the concrete algebra** (residue field `ZMod q`, discretized torus, product
Gaussian slot noise), from the cited hypotheses `PinskerAll`, `GaussKL`, the world laws, the
one-round step `Prop22`, and the smoothing estimate `Smooth8`. For these weights, which are Gaussian in the
centred representative with no wrap-around, `Smooth8` holds at precision 0 (`Lr = 1`) and can fail at positive precision at noise
rates close to 1 (for `c = 4`, `q = 5`, `Lr = 2`, `α = 4/5`, `δ = 1/10`, `m = 1` the total variation is about
`0.0052`, above `δ / (40 m) = 0.0025`). The periodized weights of `U11P_Alg` are the model for which `Smooth8` is
stated; see `U11P.theorem7_periodized`. -/
theorem theorem7_concrete (Lr : ℕ) (hL : 0 < Lr) (OutW : ℕ → ℕ → ℝ → ℝ → Prop)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hW : (dataC Lr hL OutW).toW.WorldOK) (hP : (dataC Lr hL OutW).toW.PinskerAll)
    (hK : (dataC Lr hL OutW).toW.GaussKL) (hm : (dataC Lr hL OutW).toW.OutMonoW)
    (hI : (dataC Lr hL OutW).toW.InitOut) (h22 : (dataC Lr hL OutW).toW.Prop22 Ce)
    (hS : Smooth8 (dataC Lr hL OutW)) :

    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C →
      ∀ (c N d k m q : ℕ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m → q.Prime →
        Nat.ModEq c q 1 → ∀ (α δ ε κ ℓ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
        ε = ((N * d : ℕ) * (MlweD.M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C) →
        κ = sqrt (log (1 / ε) + log ℓ) →
        C * sqrt (N * d : ℕ) * κ * (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q →
        (dataC Lr hL OutW).toW.Dist c k q α m δ →
        OutW c d ε (C * (N * d : ℕ) * κ / α * (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^
          ((1 : ℝ) / 4)) ∧
        (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
          4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ :=
  MlweI.theorem7_model (dataC Lr hL OutW) hC1 hCe hW hP hK hm hI h22 hS

end U11T7
