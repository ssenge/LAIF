import Mathlib
import CdsBcast
import CdsCompose
import CdsRatio

/-!
# Theorem 5: the connection step in broadcast CONGEST

The algorithm runs a dominating set algorithm `A₀` for `r₀` rounds, an order algorithm `A₂`
for `r₂` rounds, and then the table algorithm of `CdsBcast`, whose messages of `K` slots are
sent one slot per round. All three use messages of the same number of bits, the maximum of
their own sizes, and every message is the same for all neighbours. The output is the set
`connSet` of the connection step with the realizing edges `rpK`, so the bounds of
`connection_total` and `connection_dom` apply.
-/

namespace CdsBcastFull

open SimpleGraph Finset Cslib.Congest CongestTools CongestCode CdsConnect CdsLocal CdsCongest
  CdsTables CdsTabRec CdsBcastCore CdsBcastMsg CdsBcast CdsCompose CdsRatio
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {I : Type}

/-- The bits per message: enough for the two cited algorithms and for one slot. -/
noncomputable def bitsF (V : Type) [Fintype V] [DecidableEq V] (L R B₀ B₂ : ℕ) : ℕ :=
  max (max B₀ B₂) (nbits (Option (Slot V L R)))

theorem le_bits₀ (V : Type) [Fintype V] [DecidableEq V] (L R B₀ B₂ : ℕ) : B₀ ≤ bitsF V L R B₀ B₂ :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem le_bits₂ (V : Type) [Fintype V] [DecidableEq V] (L R B₀ B₂ : ℕ) : B₂ ≤ bitsF V L R B₀ B₂ :=
  le_trans (le_max_right _ _) (le_max_left _ _)

theorem le_bitsS (V : Type) [Fintype V] [DecidableEq V] (L R B₀ B₂ : ℕ) :
    nbits (Option (Slot V L R)) ≤ bitsF V L R B₀ B₂ :=
  le_max_right _ _

/-- The composed algorithm. -/
noncomputable def full {σ₀ σ₂ : Type} {B₀ B₂ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ)
    (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ) (id : V → ℕ) (L R K : ℕ)
    (hK : 0 < K) :=
  seq (seq (keep (pad A₀ (bitsF V L R B₀ B₂) (le_bits₀ V L R B₀ B₂))) r₀
      (fun v s => (A₀.out v s.2, s.1))
      (carry (X := Bool) (pad A₂ (bitsF V L R B₀ B₂) (le_bits₂ V L R B₀ B₂))))
    (r₀ + r₂) (fun v s => (s.2.2.1, rk₂ v s.2.2.2))
    (pad (split (TAlg.toBits (alg id L R K (3 * L - 2))) hK) (bitsF V L R B₀ B₂)
      (le_bitsS V L R B₀ B₂))

/-- The rounds: `r₀ + r₂ + K (3L + 2)`. -/
def roundsF (r₀ r₂ L K : ℕ) : ℕ := r₀ + r₂ + K * (3 * L + 2)

theorem full_broadcast {σ₀ σ₂ : Type} {B₀ B₂ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ)
    (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ) (id : V → ℕ) (L R K : ℕ)
    (hK : 0 < K) (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂) :
    IsBroadcast (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) :=
  seq_broadcast _ _ _ _ (seq_broadcast _ _ _ _ (keep_broadcast _ (pad_broadcast _ _ _ h₀))
    (carry_broadcast _ (pad_broadcast _ _ _ h₂)))
    (pad_broadcast _ _ _ (split_broadcast _ _ (TAlg.toBits_broadcast _ (alg_broadcast id L R K _))))

/-- The output of the composed algorithm is the set `sC` for the set `T` of `A₀` and the
ranks of `A₂`. -/
theorem full_out {σ₀ σ₂ : Type} {B₀ B₂ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ)
    (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ) (id : V → ℕ) (L R K : ℕ)
    (hK : 0 < K) (hL : 1 ≤ L) (G : SimpleGraph V) (inp : V → I) {d : ℕ}
    (hdom : IsDom G (outT A₀ G inp r₀))
    (hR : ∀ v, rk₂ v (A₂.run G inp r₂ v) ≤ R)
    (hd : ∀ w, (Finset.univ.filter (fun m => WReach G (fun u => rk₂ u (A₂.run G inp r₂ u))
      (3 * L) w m)).card ≤ d)
    (hKd : 9 * L * d ≤ K) :
    outT (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) G inp (roundsF r₀ r₂ L K) =
      sC G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)) id L := by
  set inp' : V → Bool × ℕ := fun v => (A₀.out v (A₀.run G inp r₀ v), rk₂ v (A₂.run G inp r₂ v))
  have hT : Tg inp' = outT A₀ G inp r₀ := by
    ext v; simp [Tg, outT, inp']
  ext v
  have hrounds : roundsF r₀ r₂ L K = (r₀ + r₂) + K * (3 * L - 2 + 4) := by
    unfold roundsF; congr 2; omega
  simp only [outT, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hrounds]
  unfold full
  rw [seq_out]
  have hinp : (fun u => (fun v (s : ℕ × _ × Bool × σ₂) => (s.2.2.1, rk₂ v s.2.2.2)) u
      ((seq (keep (pad A₀ (bitsF V L R B₀ B₂) (le_bits₀ V L R B₀ B₂)))
        r₀ (fun v s => (A₀.out v s.2, s.1))
        (carry (X := Bool) (pad A₂ (bitsF V L R B₀ B₂)
          (le_bits₂ V L R B₀ B₂)))).run G inp (r₀ + r₂) u)) = inp' := by
    funext u
    rw [seq_run, carry_run, keep_run, pad_run, pad_run]
    simp only [inp', keep_run]
  rw [hinp]
  show (split (TAlg.toBits (alg id L R K (3 * L - 2))) hK).out v
    ((pad (split (TAlg.toBits (alg id L R K (3 * L - 2))) hK) _ _).run G inp' (K * (3 * L - 2 + 4)) v) = true ↔ _
  rw [pad_run, split_out]
  show (alg id L R K (3 * L - 2)).out v ((TAlg.toBits (alg id L R K (3 * L - 2))).run G inp' _ v) = true ↔ _
  rw [TAlg.toBits_run]
  have hdom' : ∀ x, x ∉ Tg inp' → ∃ a, a ∈ Tg inp' ∧ G.Adj x a := by
    rw [hT]; exact hdom
  have hKey := hKey_of (id := id) (L := L) (K := K) (I := 3 * L - 2) (G := G) (inp := inp') rfl (d := d) hd hKd
  rw [alg_out id L R K (3 * L - 2) G inp' hK (fun v => hR v) hdom' hKey rfl v, decide_eq_true_iff]
  show v ∈ sC G (Tg inp') (cg G inp') id L ↔ _
  rw [cg, hT]
  exact Iff.rfl

/-- Theorem 5, first form: with a total dominating set `T` from `A₀` and Euler's edge bound for the
cluster graph, the composed algorithm outputs a connected dominating set of size less than
`(2 + 4/(L-1)) |T|` after `r₀ + r₂ + K (3L + 2)` rounds of broadcast
messages of `bitsF` bits. -/
theorem cds_bcast_total {σ₀ σ₂ : Type} {B₀ B₂ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ)
    (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ) (id : V → ℕ)
    (hid : Function.Injective id) (L R K : ℕ) (hK : 0 < K) (hL : 3 ≤ L)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂) (G : SimpleGraph V) (inp : V → I) {d : ℕ}
    (hG : G.Connected) (htot : IsTotalDom G (outT A₀ G inp r₀))
    (hE : GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1))
    (hR : ∀ v, rk₂ v (A₂.run G inp r₂ v) ≤ R)
    (hd : ∀ w, (Finset.univ.filter (fun m => WReach G (fun u => rk₂ u (A₂.run G inp r₂ u))
      (3 * L) w m)).card ≤ d)
    (hKd : 9 * L * d ≤ K) :
    IsBroadcast (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) ∧
    IsCDS G (outT (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) G inp (roundsF r₀ r₂ L K)) ∧
      ((outT (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) G inp (roundsF r₀ r₂ L K)).card : ℝ) <
        (2 + 4 / ((L : ℝ) - 1)) * (outT A₀ G inp r₀).card := by
  set T := outT A₀ G inp r₀
  have hdom : IsDom G T := fun x _ => htot x
  have hctr : ∀ v, ctrL G T v ∈ T := by
    intro v
    by_cases hv : v ∈ T
    · rw [ctrL_fix hv]; exact hv
    · exact (ctrL_spec hv (hdom v hv)).1
  have hfix : ∀ v ∈ T, ctrL G T v = v := fun v hv => ctrL_fix hv
  have hadj : ∀ v, v ∉ T → G.Adj v (ctrL G T v) := fun v hv => (ctrL_spec hv (hdom v hv)).2
  have htot' : ∀ a ∈ T, ∃ b ∈ T, G.Adj a b := fun a _ => by
    obtain ⟨b, hb, hab⟩ := htot a; exact ⟨b, hb, hab⟩
  rw [full_out A₀ r₀ A₂ r₂ rk₂ id L R K hK (by omega) G inp hdom hR hd hKd,
    sC_eq_connSet G T (ctrL G T) id hid hctr (by omega)]
  exact ⟨full_broadcast A₀ r₀ A₂ r₂ rk₂ id L R K hK h₀ h₂,
    connection_total G T (ctrL G T) id L _ hG hid hctr hfix hadj htot' hL hE
      (rpK_isRealizing G T (ctrL G T) id)⟩

/-- Theorem 5, second form: with a dominating set `T` from `A₀`, size at most
`(3 + 4/(L-1)) |T|`. -/
theorem cds_bcast_dom {σ₀ σ₂ : Type} {B₀ B₂ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ)
    (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ) (id : V → ℕ)
    (hid : Function.Injective id) (L R K : ℕ) (hK : 0 < K) (hL : 3 ≤ L)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂) (G : SimpleGraph V) (inp : V → I) {d : ℕ}
    (hG : G.Connected) (hdom : IsDom G (outT A₀ G inp r₀))
    (hE : GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1))
    (hR : ∀ v, rk₂ v (A₂.run G inp r₂ v) ≤ R)
    (hd : ∀ w, (Finset.univ.filter (fun m => WReach G (fun u => rk₂ u (A₂.run G inp r₂ u))
      (3 * L) w m)).card ≤ d)
    (hKd : 9 * L * d ≤ K) :
    IsBroadcast (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) ∧
    IsCDS G (outT (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) G inp (roundsF r₀ r₂ L K)) ∧
      ((outT (full A₀ r₀ A₂ r₂ rk₂ id L R K hK) G inp (roundsF r₀ r₂ L K)).card : ℝ) ≤
        (3 + 4 / ((L : ℝ) - 1)) * (outT A₀ G inp r₀).card := by
  set T := outT A₀ G inp r₀
  have hctr : ∀ v, ctrL G T v ∈ T := by
    intro v
    by_cases hv : v ∈ T
    · rw [ctrL_fix hv]; exact hv
    · exact (ctrL_spec hv (hdom v hv)).1
  have hfix : ∀ v ∈ T, ctrL G T v = v := fun v hv => ctrL_fix hv
  have hadj : ∀ v, v ∉ T → G.Adj v (ctrL G T v) := fun v hv => (ctrL_spec hv (hdom v hv)).2
  rw [full_out A₀ r₀ A₂ r₂ rk₂ id L R K hK (by omega) G inp hdom hR hd hKd,
    sC_eq_connSet G T (ctrL G T) id hid hctr (by omega)]
  exact ⟨full_broadcast A₀ r₀ A₂ r₂ rk₂ id L R K hK h₀ h₂,
    connection_dom G T (ctrL G T) id L _ hG hid hctr hfix hadj hL hE
      (rpK_isRealizing G T (ctrL G T) id)⟩

/-- The number of slot values, which gives `bitsF ≤ max B₀ B₂ + ⌈log₂ (that number)⌉`:
logarithmic in `|V|`, `L` and `R`. -/
theorem card_slot (L R : ℕ) :
    Fintype.card (Option (Slot V L R)) =
      1 + (2 * Fintype.card V * (R + 1) +
        3 * Fintype.card V * 3 * L * (R + 1) * (1 + 3 * Fintype.card V ^ 4)) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  have h3 : Fintype.card S3 = 3 := rfl
  rw [h3]
  ring

end CdsBcastFull
