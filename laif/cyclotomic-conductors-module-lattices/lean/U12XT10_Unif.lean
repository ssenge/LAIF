import Mathlib
import CycC

/-!
# Theorem 10: uniformity statements

* the image of a uniform element under a homomorphism of finite abelian groups is uniform on the image
  (all fibres over the image have the same number of elements);
* the window lemma over `F_q`: in the space `{p : deg p < n, g ∣ p}` of the multiples of a monic divisor `g`
  of a polynomial `f` with `f(0) ≠ 0`, with `deg g ≤ n/2`, the coefficient vectors of the lower half window
  `0 ≤ j < n/2` and of the upper half window `n/2 ≤ j < n` are uniformly distributed (every value has the
  same number of preimages), and the full windows of size `κ = n - deg g` are bijective images.
-/

namespace U12XT10

open Polynomial

section Fibres

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Fibres of a homomorphism over points of the image have the same cardinality. -/
theorem fibre_card_const (f : G →+ H) (h h' : H) (hh : h ∈ f.range) (hh' : h' ∈ f.range) :
    Nat.card {x : G // f x = h} = Nat.card {x : G // f x = h'} := by
  obtain ⟨g, rfl⟩ := hh
  obtain ⟨g', rfl⟩ := hh'
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1 + (g' - g), by simp [x.2]⟩
      invFun := fun x => ⟨x.1 - (g' - g), by simp [x.2]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }

/-- Uniformity of the image: in a finite group, every fibre over a point of the image has the cardinality of the
kernel. -/
theorem fibre_card_eq_ker (f : G →+ H) (h : H) (hh : h ∈ f.range) :
    Nat.card {x : G // f x = h} = Nat.card f.ker := by
  have := fibre_card_const f 0 h (zero_mem _) hh
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [AddMonoidHom.mem_ker]))

end Fibres

section Window

variable {F : Type*} [Field F]

/-- The multiples of `g` of degree below `n`, as the image of the polynomials of degree below `κ` under
multiplication by `g`. -/
noncomputable def mult (g : F[X]) (κ : ℕ) : Submodule F F[X] :=
  (degreeLT F κ).map (LinearMap.mulLeft F g)

theorem mem_mult (g : F[X]) (κ n : ℕ) (hgm : g.Monic) (hg : g.natDegree + κ = n) (p : F[X]) :
    p ∈ mult g κ ↔ p.degree < n ∧ g ∣ p := by
  have hg0 : g ≠ 0 := hgm.ne_zero
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : w.degree < κ := mem_degreeLT.1 hw
    refine ⟨?_, dvd_mul_right _ _⟩
    show (g * w).degree < n
    by_cases hw0 : w = 0
    · simp [hw0]
    · rw [degree_mul, degree_eq_natDegree hg0, degree_eq_natDegree hw0]
      rw [degree_eq_natDegree hw0] at hw'
      rw [← hg]; norm_cast at hw' ⊢; omega
  · rintro ⟨hp, w, rfl⟩
    refine ⟨w, mem_degreeLT.2 ?_, rfl⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    · rw [degree_mul, degree_eq_natDegree hg0, degree_eq_natDegree hw0] at hp
      rw [degree_eq_natDegree hw0]
      rw [← hg] at hp; norm_cast at hp ⊢; omega

theorem finrank_mult (g : F[X]) (κ : ℕ) (hg : g ≠ 0) : Module.finrank F (mult g κ) = κ := by
  have hinj : Function.Injective (LinearMap.mulLeft F g) := fun a b h => mul_left_cancel₀ hg h
  rw [mult, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
  rw [LinearEquiv.finrank_eq (degreeLTEquiv F κ)]
  simp

/-- Upper window coefficients. -/
noncomputable def topWin (n κ : ℕ) : F[X] →ₗ[F] (Fin κ → F) :=
  LinearMap.pi (fun j : Fin κ => Polynomial.lcoeff F (n - κ + j))

/-- Lower window coefficients. -/
noncomputable def botWin (κ : ℕ) : F[X] →ₗ[F] (Fin κ → F) :=
  LinearMap.pi (fun j : Fin κ => Polynomial.lcoeff F j)

variable (f g : F[X]) (n κ : ℕ)

/-- The full upper and lower windows are bijective on the multiples of `g`. -/
theorem window_bijective (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f) (hg : g.natDegree + κ = n) (hgm : g.Monic) :
    Function.Bijective ((topWin n κ).domRestrict (mult g κ)) ∧
    Function.Bijective ((botWin κ).domRestrict (mult g κ)) := by
  have hfin : Module.finrank F (mult g κ) = Module.finrank F (Fin κ → F) := by
    rw [finrank_mult g κ hgm.ne_zero]; simp
  haveI : Module.Finite F (degreeLT F κ) := Module.Finite.equiv (degreeLTEquiv F κ).symm
  haveI : Module.Finite F (mult g κ) := by unfold mult; infer_instance
  have key : ∀ p ∈ mult g κ, ((∀ j, n - κ ≤ j → p.coeff j = 0) → p = 0) ∧
      ((∀ j, j < κ → p.coeff j = 0) → p = 0) := by
    intro p hp
    obtain ⟨hpd, hdvd⟩ := (mem_mult g κ n hgm hg p).1 hp
    exact CycC.lemma13d_window f g p n κ hf0 hgf hg hgm hpd hdvd
  have hκn : κ ≤ n := by omega
  have inj1 : Function.Injective ((topWin n κ).domRestrict (mult g κ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ⟨p, hp⟩ h0
    have hd : p.degree < n := ((mem_mult g κ n hgm hg p).1 hp).1
    have : p = 0 := (key p hp).1 (fun j hj => by
      by_cases hjn : j < n
      · have := congrFun h0 ⟨j - (n - κ), by omega⟩
        simpa [topWin, show n - κ + (j - (n - κ)) = j by omega] using this
      · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hd (by exact_mod_cast not_lt.1 hjn)))
    simp [this]
  have inj2 : Function.Injective ((botWin κ).domRestrict (mult g κ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ⟨p, hp⟩ h0
    have : p = 0 := (key p hp).2 (fun j hj => by
      have := congrFun h0 ⟨j, hj⟩
      simpa [botWin] using this)
    simp [this]
  exact ⟨⟨inj1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 inj1⟩,
    ⟨inj2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 inj2⟩⟩

/-- Sub-windows are uniform. For every injective choice `ι : Fin h → Fin κ` of positions inside the lower window,
all values of the coefficient vector `(coeff_{ι i} p)_i`, `p` a multiple of `g` of degree below `n`, have the same
number of preimages. -/
theorem sub_window_uniform_bot (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f) (hg : g.natDegree + κ = n)
    (hgm : g.Monic) {h : ℕ} (ι : Fin h → Fin κ) (hι : Function.Injective ι) (t t' : Fin h → F) :
    Nat.card {p : mult g κ // (LinearMap.funLeft F F ι ∘ₗ (botWin κ).domRestrict (mult g κ)) p = t} =
    Nat.card {p : mult g κ // (LinearMap.funLeft F F ι ∘ₗ (botWin κ).domRestrict (mult g κ)) p = t'} := by
  have hs : Function.Surjective (LinearMap.funLeft F F ι ∘ₗ (botWin κ).domRestrict (mult g κ)) :=
    (LinearMap.funLeft_surjective_of_injective F F ι hι).comp
      (window_bijective f g n κ hf0 hgf hg hgm).2.2
  exact fibre_card_const (LinearMap.funLeft F F ι ∘ₗ (botWin κ).domRestrict (mult g κ)).toAddMonoidHom t t'
    (by obtain ⟨x, hx⟩ := hs t; exact ⟨x, hx⟩) (by obtain ⟨x, hx⟩ := hs t'; exact ⟨x, hx⟩)

/-- Same for the upper window. -/
theorem sub_window_uniform_top (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f) (hg : g.natDegree + κ = n)
    (hgm : g.Monic) {h : ℕ} (ι : Fin h → Fin κ) (hι : Function.Injective ι) (t t' : Fin h → F) :
    Nat.card {p : mult g κ // (LinearMap.funLeft F F ι ∘ₗ (topWin n κ).domRestrict (mult g κ)) p = t} =
    Nat.card {p : mult g κ // (LinearMap.funLeft F F ι ∘ₗ (topWin n κ).domRestrict (mult g κ)) p = t'} := by
  have hs : Function.Surjective (LinearMap.funLeft F F ι ∘ₗ (topWin n κ).domRestrict (mult g κ)) :=
    (LinearMap.funLeft_surjective_of_injective F F ι hι).comp
      (window_bijective f g n κ hf0 hgf hg hgm).1.2
  exact fibre_card_const (LinearMap.funLeft F F ι ∘ₗ (topWin n κ).domRestrict (mult g κ)).toAddMonoidHom t t'
    (by obtain ⟨x, hx⟩ := hs t; exact ⟨x, hx⟩) (by obtain ⟨x, hx⟩ := hs t'; exact ⟨x, hx⟩)

end Window

end U12XT10
