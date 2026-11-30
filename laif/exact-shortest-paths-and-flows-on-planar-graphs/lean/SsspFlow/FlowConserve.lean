import SsspFlow.ExactSize

/-!
# The flows of the passes are st-flows of the network

For a planar network `N` with a simple path `R` from `s = v 0` to `t = v L`, the passes work with face potentials:
the flow of potentials `ψ` on the faces with `J` units along `R` is `flow R.plane ψ J`, and `R.plane.Feas c y` asks
for potentials whose flow of value `y` is below the capacities `c`. This file connects these flows to the st-flows of
the network itself.

* `RPath.IsStFlow`: an antisymmetric function on the darts whose net outflow is `y` at `s`, `-y` at `t` and `0` at
  every other node.
* `RPath.flow_isStFlow`: the flow of any face potentials with `J` units along `R` is an st-flow of value `J`.
* `RPath.feas_of_stFlow`: on a planar connected network, an st-flow of value `y` below `c` gives `Feas c y`.
* `RPath.isMaxStFlow`: hence a largest feasible value in the potential form is the maximum st-flow value.
* `RPath.exists_maxStFlow`: the maximum st-flow value exists and is the capacity of a closed chain of the dual map
  with `σ`-sum 1.
* `RPath.exact_stFlow`: under `Plane.Exact`, the flow of the floor potentials of step 3 is an integer st-flow of
  value `λ` below the capacities on every dart, and no st-flow below the capacities has a larger value.
* `triPath_stFlow`: on the triangle with capacity 3 on every dart there is an st-flow of value 6 below the
  capacities, and none of value 7.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open FlowScaling

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

namespace Net

/-- The net outflow of `f` at the node `u`. -/
def netOut (f : N.G.Dart → ℤ) (u : V) : ℤ := ∑ x ∈ Finset.univ.filter (fun x : N.G.Dart => x.fst = u), f x

/-- An st-flow of value `y` from `v 0` to `v L`: antisymmetric on the two darts of an edge, with net outflow `y` at
`v 0`, `-y` at `v L` and `0` at every other node. -/
def RPath.IsStFlow (R : N.RPath) (f : N.G.Dart → ℤ) (y : ℤ) : Prop :=
  (∀ x, f x.symm = -f x) ∧
    ∀ u, netOut f u = (if u = R.v 0 then y else 0) - (if u = R.v R.L then y else 0)

theorem netOut_eq (f : N.G.Dart → ℤ) (u : V) :
    netOut f u = ∑ x, (if x.fst = u then (1 : ℤ) else 0) * f x := by
  unfold netOut
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- Gradients of face potentials vanish against functions that are constant at every node. -/
theorem sum_grad (θ : N.toRot.dual.Vertex → ℤ) (q : N.G.Dart → ℤ) (hq : ∀ x, q (N.rotPerm x) = q x) :
    ∑ y, q y * (θ (N.toRot.dual.tail y.symm) - θ (N.toRot.dual.tail y)) = 0 := by
  have ht : ∀ z : N.G.Dart, N.toRot.dual.tail z.symm = N.toRot.dual.tail (N.rotPerm.symm z) := fun z => by
    have h := N.toRot.dual.tail_rot (N.rotPerm.symm z)
    have e : N.toRot.dual.rot (N.rotPerm.symm z) = z.symm := by
      show (N.rotPerm (N.rotPerm.symm z)).symm = z.symm
      rw [Equiv.apply_symm_apply]
    rw [e] at h
    exact h
  have h1 : ∑ y, q y * θ (N.toRot.dual.tail y.symm) = ∑ y, q y * θ (N.toRot.dual.tail y) := by
    calc ∑ y, q y * θ (N.toRot.dual.tail y.symm)
        = ∑ y, q y * θ (N.toRot.dual.tail (N.rotPerm.symm y)) :=
          Finset.sum_congr rfl fun y _ => by rw [ht]
      _ = ∑ y, q (N.rotPerm y) * θ (N.toRot.dual.tail (N.rotPerm.symm (N.rotPerm y))) :=
          (Equiv.sum_comp N.rotPerm fun y => q y * θ (N.toRot.dual.tail (N.rotPerm.symm y))).symm
      _ = ∑ y, q y * θ (N.toRot.dual.tail y) :=
          Finset.sum_congr rfl fun y _ => by rw [hq, Equiv.symm_apply_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_self]

/-- The darts of `R` against a function that is constant at every node. -/
theorem RPath.sum_sig (R : N.RPath) (hL : 1 ≤ R.L) (q : N.G.Dart → ℤ) (hq : ∀ x, q (N.rotPerm x) = q x) :
    ∑ y, q y * R.sig y = q (R.a 0).symm - q (R.a (R.L - 1)) := by
  have hbL : (R.a (R.L - 1)).fst = R.v R.L := by
    have := R.fst (R.L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL] at this
  have h := N.toRot.sum_count_of_isWalk q hq (R.isWalk_lst (xa := (R.a 0).symm) (R.snd 0 hL) hbL)
  rw [← h]
  exact Finset.sum_congr rfl fun y _ => by rw [R.sig_count]; rfl

theorem RPath.v0_ne_vL (R : N.RPath) (hL : 1 ≤ R.L) : R.v 0 ≠ R.v R.L := fun h => by
  have := R.inj 0 R.L (Nat.zero_le _) le_rfl h
  omega

/-- The net outflow of the darts of `R` with their signs. -/
theorem RPath.netOut_sig (R : N.RPath) (hL : 1 ≤ R.L) (u : V) :
    netOut R.sig u = (if u = R.v 0 then 1 else 0) - (if u = R.v R.L then 1 else 0) := by
  have hbL : (R.a (R.L - 1)).fst = R.v R.L := by
    have := R.fst (R.L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL] at this
  rw [netOut_eq, R.sum_sig hL _ fun x => by by_cases h : x.fst = u <;> simp [h]]
  have h0 : (R.a 0).symm.fst = R.v 0 := R.snd 0 hL
  rw [h0, hbL]
  have e : ∀ w : V, (if w = u then (1 : ℤ) else 0) = if u = w then 1 else 0 := fun w => by
    by_cases h : u = w
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e, e]

/-- **The flow of face potentials with `J` units along `R` is an st-flow of value `J`.** -/
theorem RPath.flow_isStFlow (R : N.RPath) (hL : 1 ≤ R.L) (ψ : N.toRot.dual.Vertex → ℤ) (J : ℤ) :
    R.IsStFlow (flow R.plane ψ J) J := by
  refine ⟨fun x => flow_rev R.plane ψ J x, fun u => ?_⟩
  have hg := sum_grad ψ (fun x => if x.fst = u then (1 : ℤ) else 0) fun x => by
    by_cases h : x.fst = u <;> simp [h]
  have hs := R.netOut_sig hL u
  rw [netOut_eq] at hs ⊢
  have e : ∀ x : N.G.Dart, (if x.fst = u then (1 : ℤ) else 0) * flow R.plane ψ J x =
      (if x.fst = u then (1 : ℤ) else 0) * (ψ (N.toRot.dual.tail x.symm) - ψ (N.toRot.dual.tail x)) +
        J * ((if x.fst = u then (1 : ℤ) else 0) * R.sig x) := fun x => by
    show _ * (ψ (N.toRot.dual.tail x.symm) - ψ (N.toRot.dual.tail x) + R.sig x * J) = _
    ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, hg, ← Finset.mul_sum, hs]
  split_ifs <;> ring

/-- **An st-flow of value `y` below `c` gives potentials of the passes**, on a planar connected network. -/
theorem RPath.feas_of_stFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c f : N.G.Dart → ℤ} {y : ℤ} (hf : R.IsStFlow f y) (hle : ∀ x, f x ≤ c x) : R.plane.Feas c y := by
  classical
  set g : N.G.Dart → ℤ := fun x => f x - y * R.sig x with hgdef
  have hgo : ∀ u, netOut g u = 0 := fun u => by
    have a : netOut g u = netOut f u - y * netOut R.sig u := by
      simp only [netOut, hgdef, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [a, hf.2 u, R.netOut_sig hL u]
    split_ifs <;> ring
  obtain ⟨π, h1, h2⟩ := N.toRot.exists_face_potential hpl hcon g
    (fun x => by
      show f x.symm - y * R.sig x.symm = -(f x - y * R.sig x)
      rw [hf.1, R.sig_symm]
      ring)
    (fun q hq => by
      -- `q` is constant at every node, so the sum splits into net outflows of `g`
      have hqc : ∀ x x' : N.G.Dart, x.fst = x'.fst → q x = q x' := fun x x' h =>
        N.toRot.apply_eq_of_tail_eq q hq (N.tail_eq_iff.2 h)
      have split : ∑ x, q x * (g x : ℚ) =
          ∑ u : V, ∑ x ∈ Finset.univ.filter (fun x : N.G.Dart => x.fst = u), q x * (g x : ℚ) :=
        (Finset.sum_fiberwise Finset.univ (fun x : N.G.Dart => x.fst) _).symm
      rw [split]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : ∃ x₀ : N.G.Dart, x₀.fst = u
      · obtain ⟨x₀, hx₀⟩ := hu
        have e : ∑ x ∈ Finset.univ.filter (fun x : N.G.Dart => x.fst = u), q x * (g x : ℚ) =
            q x₀ * ((netOut g u : ℤ) : ℚ) := by
          rw [netOut]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hqc x x₀ ((Finset.mem_filter.1 hx).2.trans hx₀.symm)]
        rw [e, hgo u]
        simp
      · push Not at hu
        refine Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (hu x))
  have hπd : ∀ x, π (N.toRot.dual.rot x) = π x := fun x => by
    have h := h1 (N.rotPerm x).symm
    change π (N.rotPerm.symm (N.rotPerm x).symm.symm) = π (N.rotPerm x).symm at h
    rw [SimpleGraph.Dart.symm_symm, Equiv.symm_apply_apply] at h
    exact h.symm
  have hdiff : ∀ x : N.G.Dart, π x.symm - π x = g x := fun x => by
    have a := h1 x.symm
    change π (N.rotPerm.symm x.symm.symm) = π x.symm at a
    rw [SimpleGraph.Dart.symm_symm] at a
    rw [← a]
    exact h2 x
  obtain ⟨θ, hθ⟩ : ∃ θ : N.toRot.dual.Vertex → ℤ, ∀ x, θ (N.toRot.dual.tail x) = π x :=
    ⟨fun F => π (N.toRot.dual.exists_tail_eq F).choose, fun x =>
      N.toRot.dual.apply_eq_of_tail_eq π hπd (N.toRot.dual.exists_tail_eq _).choose_spec⟩
  refine ⟨θ, fun e => ?_⟩
  show θ (N.toRot.dual.tail e.symm) - θ (N.toRot.dual.tail e) ≤ c e - R.sig e * y
  rw [hθ, hθ, hdiff e]
  have := hle e
  simp only [hgdef]
  linarith

/-- **A largest feasible value is the maximum st-flow value.** If `λ` is feasible in the potential form of the
passes and no larger value is, then there is an st-flow of value `λ` below `c`, and every st-flow below `c` has
value at most `λ`. -/
theorem RPath.isMaxStFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} {lam : ℤ} (hF : R.plane.Feas c lam) (hmax : ∀ y, R.plane.Feas c y → y ≤ lam) :
    (∃ f, R.IsStFlow f lam ∧ ∀ x, f x ≤ c x) ∧
      ∀ (f : N.G.Dart → ℤ) (y : ℤ), R.IsStFlow f y → (∀ x, f x ≤ c x) → y ≤ lam := by
  obtain ⟨ψ, hψ⟩ := hF
  refine ⟨⟨flow R.plane ψ lam, R.flow_isStFlow hL ψ lam, fun e => ?_⟩, fun f y hf hle =>
    hmax y (R.feas_of_stFlow hpl hcon hL hf hle)⟩
  have := hψ e
  show ψ (R.plane.lft e) - ψ (R.plane.rgt e) + R.plane.σ e * lam ≤ c e
  linarith

/-- **Part 4 of the Exactness Lemma on the network.** Under `Plane.Exact`, for distances `dr` of the reduced lengths
attained along chains of fewer than `M` darts, the flow of the floor potentials is an integer st-flow of value `λ`
below the capacities on every dart, and every st-flow below the capacities has value at most `λ`. -/
theorem RPath.exact_stFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} {lam : ℤ} {M : ℕ} {S β : ℤ} {Φ : N.toRot.dual.Vertex → ℤ}
    (hex : R.plane.Exact c lam M S β Φ) (f₀ : N.toRot.dual.Vertex) (dr : N.toRot.dual.Vertex → ℤ)
    (hdr : ∀ e, dr (R.plane.lft e) ≤ dr (R.plane.rgt e) + R.plane.red S ((β + S - 1) / S) β c Φ e)
    (hQ : ∀ x, ∃ Q, R.plane.Chain Q f₀ x ∧ Q.length < M ∧
      (Q.map (R.plane.red S ((β + S - 1) / S) β c Φ)).sum = dr x) :
    R.IsStFlow (flow R.plane (fun x => (dr x - Φ f₀ + Φ x) / S) lam) lam ∧
      (∀ e, flow R.plane (fun x => (dr x - Φ f₀ + Φ x) / S) lam e ≤ c e) ∧
      ∀ (f : N.G.Dart → ℤ) (y : ℤ), R.IsStFlow f y → (∀ x, f x ≤ c x) → y ≤ lam := by
  obtain ⟨⟨hlam, -⟩, hfl, hmax⟩ := hex
  have hle := hfl f₀ dr hdr hQ
  rw [hlam] at hle hmax
  exact ⟨R.flow_isStFlow hL _ lam, hle, fun f y hf hl => hmax y (R.feas_of_stFlow hpl hcon hL hf hl)⟩

/-- **Maximum st-flow and minimum cut.** On a planar connected network with a simple path `R` of at least one edge
and nonnegative capacities, there is a value `λ` with an st-flow of value `λ` below the capacities, no st-flow
below the capacities of larger value, and a closed chain of the dual map without repeated darts, with `σ`-sum 1 and
capacity `λ`. -/
theorem RPath.exists_maxStFlow (R : N.RPath) (hpl : N.toRot.Planar) (hcon : N.toRot.Connected) (hL : 1 ≤ R.L)
    {c : N.G.Dart → ℤ} (hc : ∀ d, 0 ≤ c d) :
    ∃ lam : ℤ, (∃ f, R.IsStFlow f lam ∧ ∀ x, f x ≤ c x) ∧
      (∀ (f : N.G.Dart → ℤ) (y : ℤ), R.IsStFlow f y → (∀ x, f x ≤ c x) → y ≤ lam) ∧
      ∃ (Z : List N.G.Dart) (z : N.toRot.dual.Vertex), R.plane.Chain Z z z ∧ (Z.map R.plane.σ).sum = 1 ∧
        (Z.map c).sum = lam ∧ Z.Nodup := by
  obtain ⟨lam, Z, z, hF, hZ, hZσ, hZc, hnd⟩ := R.exists_cut hpl hcon hL hc
  have hmax : ∀ y, R.plane.Feas c y → y ≤ lam := fun y ⟨ψ, hψ⟩ => by
    have := R.plane.le_cut (c := c) hZ hZσ hZc (S := 1) (y := y) (ψ := ψ) fun e => by
      have := hψ e
      linarith
    linarith
  obtain ⟨h1, h2⟩ := R.isMaxStFlow hpl hcon hL hF hmax
  exact ⟨lam, h1, h2, Z, z, hZ, hZσ, hZc, hnd⟩

end Net

/-- **The st-flows have content.** On the triangle with the path 0, 1, 2 and capacity 3 on every dart there is an
st-flow of value 6 below the capacities, and there is no st-flow of value 7 below them. -/
theorem triPath_stFlow :
    (∃ f, triPath.IsStFlow f 6 ∧ ∀ x, f x ≤ 3) ∧
      ¬ ∃ f, triPath.IsStFlow f 7 ∧ ∀ x, f x ≤ 3 := by
  obtain ⟨lam, Z, z, hF, hZ, hZσ, hZc, -⟩ :=
    triPath.exists_cut triNet_planar triNet_connected (by decide) (c := fun _ => (3 : ℤ)) fun _ => by norm_num
  have h6 : lam = 6 := triPath_cut.2.2.2.2 lam Z z hF hZ hZσ hZc
  subst h6
  have hmax : ∀ y, triPath.plane.Feas (fun _ => 3) y → y ≤ 6 := fun y ⟨ψ, hψ⟩ => by
    have := triPath.plane.le_cut (c := fun _ => (3 : ℤ)) hZ hZσ hZc (S := 1) (y := y) (ψ := ψ) fun e => by
      have := hψ e
      linarith
    linarith
  obtain ⟨h1, h2⟩ := triPath.isMaxStFlow triNet_planar triNet_connected (by decide) hF hmax
  refine ⟨h1, fun ⟨f, hf, hle⟩ => ?_⟩
  have := h2 f 7 hf hle
  omega

end SsspFlow.Congest
