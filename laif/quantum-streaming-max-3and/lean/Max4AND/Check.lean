import Max4AND.Data

/-!
# Max-4AND snapshot certificate

Labels are `k < 2L`: label `k < L` is the positive literal in bucket `k`, label `k ≥ L` the
negative literal in bucket `k - L`. A variable in bucket `i` is set to 1 with probability
`R[i]/1000`, so a literal with label `k` is true with probability `q k / 1000`.

The score of a clause with labels `a, b, c, d` is
`H a b c d = c0 + u a + u b + u c + u d + p a b + p a c + p a d + p b c + p b d + p c d`
(units 10^-9).

* `quadsOk`: `1000 · H a b c d ≤ q a · q b · q c · q d` for all labels (constraint 1: the score is
  at most the probability that independent rounding satisfies the AND clause).
* `recordsOk`: a record element is `e < 4L` with label `e / 2` and value `τ = e % 2` of its variable
  under a fixed assignment. For every multiset of four elements,
  `1000 H + Σ (lamLo[2i+τ] (E[i] - 1000 s) + lamUp[2i+τ] (1000 s - E[i+1]))` is at least `rho`
  when all four literals are true under `τ`, and at least `0` otherwise (constraint 2).
* `lamOk`: all multipliers are nonnegative, and `edgesOk`: the edges increase from -1000 to 1000.

All conditions together give the two properties of the snapshot certificate with ratio
`rho / 10^12`.
-/

namespace Max4AND
open Data

/-- Entry `i` of a list of integers, `0` outside the list. -/
def ent (xs : List Int) (i : Nat) : Int := xs.getD i 0

/-- Probability (in units of 1/1000) that the literal with label `k` is true. -/
def q (k : Nat) : Int := if k < L then ent R k else 1000 - ent R (k - L)

/-- Pair coefficient of labels `a` and `b`. -/
def pp (a b : Nat) : Int := ent (p.getD a []) b

/-- Score of a clause with labels `a, b, c, d` (units 10^-9). -/
def H (a b c d : Nat) : Int :=
  c0 + ent u a + ent u b + ent u c + ent u d +
    pp a b + pp a c + pp a d + pp b c + pp b d + pp c d

/-- Sign of the literal with label `k`. -/
def sgn (k : Nat) : Int := if k < L then 1 else -1

/-- Bucket-bound term of a record element `e` (units 10^-12). -/
def contrib (e : Nat) : Int :=
  let k := e / 2
  let i := k % L
  let j := 2 * i + e % 2
  ent lamLo j * (ent E i - 1000 * sgn k) + ent lamUp j * (1000 * sgn k - ent E (i + 1))

/-- The literal of element `e` is true under its value `τ = e % 2`. -/
def litTrue (e : Nat) : Bool := (decide (e / 2 < L)) == (e % 2 == 1)

/-- Constraint 1 over all multisets of four labels. -/
def quadsOk : Bool :=
  (List.range (2 * L)).all fun a =>
    (List.range' a (2 * L - a)).all fun b =>
      (List.range' b (2 * L - b)).all fun c =>
        (List.range' c (2 * L - c)).all fun d =>
          decide (1000 * H a b c d ≤ q a * q b * q c * q d)

/-- Value of a record with elements `e₁, e₂, e₃, e₄` (units 10^-12). -/
def val (e₁ e₂ e₃ e₄ : Nat) : Int :=
  1000 * H (e₁ / 2) (e₂ / 2) (e₃ / 2) (e₄ / 2) + contrib e₁ + contrib e₂ + contrib e₃ + contrib e₄

/-- Constraint 2 over all multisets of four record elements whose smallest element is `e₁`. -/
def recordsFrom (r : Int) (e₁ : Nat) : Bool :=
  (List.range' e₁ (4 * L - e₁)).all fun e₂ =>
    (List.range' e₂ (4 * L - e₂)).all fun e₃ =>
      (List.range' e₃ (4 * L - e₃)).all fun e₄ =>
        if litTrue e₁ && litTrue e₂ && litTrue e₃ && litTrue e₄ then decide (r ≤ val e₁ e₂ e₃ e₄)
        else decide (0 ≤ val e₁ e₂ e₃ e₄)

/-- Constraint 2 over all multisets of four record elements, with ratio `r`. -/
def recordsOk (r : Int) : Bool := (List.range (4 * L)).all (recordsFrom r)

/-- Nonnegative multipliers. -/
def lamOk : Bool := lamLo.all (fun x => decide (0 ≤ x)) && lamUp.all (fun x => decide (0 ≤ x))

/-- Increasing bucket edges from -1 to 1, rounding probabilities in `[0, 1]`. -/
def edgesOk : Bool :=
  E.length == L + 1 && R.length == L && ent E 0 == -1000 && ent E L == 1000 &&
  (List.range L).all (fun i => decide (ent E i < ent E (i + 1))) &&
  R.all (fun x => decide (0 ≤ x ∧ x ≤ 1000))

theorem edges_ok : edgesOk = true := by decide +kernel
theorem lam_ok : lamOk = true := by decide +kernel
theorem quads_ok : quadsOk = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem records_ok : recordsOk rho = true := by decide +kernel

/-- All conditions of the certificate hold. -/
theorem certificate_ok : edgesOk && lamOk && quadsOk && recordsOk rho = true := by
  rw [edges_ok, lam_ok, quads_ok, records_ok]; rfl

/-- The certified ratio `rho / 10^12 = 0.12053` exceeds `0.11907`, the classical streaming bound. -/
theorem rho_gt_classical : (119070000000 : Int) < rho := by decide

/-- Content: the record check fails for a ratio above the value of one satisfied record. -/
theorem records_fail_above : recordsOk rhoBad = false := by decide +kernel

end Max4AND
