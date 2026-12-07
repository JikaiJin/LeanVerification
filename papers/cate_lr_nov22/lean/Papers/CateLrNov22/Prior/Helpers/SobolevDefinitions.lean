module
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.CoordinateSchwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.CateLrNov22.Prior.Helpers.FourierInterpolation
public import Papers.CateLrNov22.Prior.Helpers.SchwartzEnergy
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.RealEnergy
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import StatLean.NonparametricStatistics.RKHS.Moore
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics FourierTransform
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
variable (d : ℕ)
/-- In [dimension d](hyp:d), the [coordinate derivative](goal) of [a real function](hyp:f)
with [specified derivative counts for each coordinate](hyp:beta) is obtained by
successively differentiating in those coordinate directions. -/
def coordinateDerivative (beta : Fin d → ℕ) (f : Euclid d → ℝ) : Euclid d → ℝ :=
  ((List.finRange d).flatMap (fun j => List.replicate (beta j) j)).foldr
    (fun j g x => fderiv ℝ g x (WithLp.toLp 2 (Pi.single j 1))) f
/-- For [a real function](hyp:f) in [dimension d](hyp:d), the [Schwartz decay
condition](goal) requires every coordinate derivative multiplied by every coordinate
monomial to be bounded uniformly over the whole space. -/
def assumption_definition_1_decay (f : Euclid d → ℝ) : Prop :=
  ∀ beta beta' : Fin d → ℕ, ∃ C : ℝ, ∀ x,
    |(∏ j, x j^(beta j))*coordinateDerivative d beta' f x| ≤ C
/-- For [a smooth real function](hyp:f) in [dimension d](hyp:d), [membership in the
Schwartz class](goal) requires [every coordinate derivative multiplied by every
coordinate monomial to be uniformly bounded](step:1). -/
structure definition_1 (f : {f : Euclid d → ℝ // ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f}) : Prop where
  decay : assumption_definition_1_decay d f.1
/-- For [a real function](hyp:f) in [dimension d](hyp:d), the [decay assumption](goal)
requires every coordinate derivative multiplied by every coordinate monomial to be
uniformly bounded. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def assumption_pin_19 (f : Euclid d → ℝ) : Prop := assumption_definition_1_decay d f
/-- In dimension d, for [a smooth real function](hyp:f), [the coordinate decay definition holds if
and only if the function is represented exactly by a Schwartz function](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma schwartz_equivalence (f : {f : Euclid d → ℝ // ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f}) :
    definition_1 d f ↔ ∃ F : SchwartzMap (Euclid d) ℝ, (F : Euclid d → ℝ) = f.1 := by
  constructor
  · intro hf
    obtain ⟨F, hF⟩ := CoordinateSchwartz.exists_map f.1 f.2 (by
      intro beta beta'
      obtain ⟨C, hC⟩ := hf.decay beta beta'
      refine ⟨C, ?_⟩
      rintro y ⟨x, rfl⟩
      exact hC x)
    exact ⟨F, funext hF⟩
  · rintro ⟨F, hF⟩
    constructor
    rw [← hF]
    intro beta beta'
    let js := (List.finRange d).flatMap (fun j => List.replicate (beta' j) j)
    let G : SchwartzMap (Euclid d) ℝ :=
      js.foldr (fun j g => LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) g) F
    have hcoe (ks : List (Fin d)) :
        ((ks.foldr (fun j g => LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) g) F :
          SchwartzMap (Euclid d) ℝ) : Euclid d → ℝ) =
        ks.foldr (fun j g x => fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)))
          (F : Euclid d → ℝ) := by
      induction ks with
      | nil => rfl
      | cons j ks ih =>
        funext x
        simp only [List.foldr_cons, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        rw [ih]
    have hG : (G : Euclid d → ℝ) = coordinateDerivative d beta' F := hcoe js
    have ht' (t : Finset (Fin d)) :
        (fun x : Euclid d => ∏ j ∈ t, (x j)^(beta j)).HasTemperateGrowth := by
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using Function.HasTemperateGrowth.const (1 : ℝ)
      | @insert j t hj ih =>
        simp only [Finset.prod_insert hj]
        exact ((EuclideanSpace.proj j).hasTemperateGrowth.pow (beta j)).mul ih
    have ht := ht' Finset.univ
    let H : SchwartzMap (Euclid d) ℝ :=
      SchwartzMap.smulLeftCLM ℝ (fun x : Euclid d => ∏ j, (x j)^(beta j)) G
    refine ⟨SchwartzMap.seminorm ℝ 0 0 H, ?_⟩
    intro x
    simpa only [H, SchwartzMap.smulLeftCLM_apply_apply ht, hG, smul_eq_mul,
      Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ H x
/-- In [dimension d](hyp:d), the [angular-frequency Fourier transform](goal) of
[a real function](hyp:f) at [frequency xi](hyp:xi) is its integral against the
complex exponential with phase minus the inner product of position and frequency. -/
def angularFourier (f : Euclid d → ℝ) (xi : Euclid d) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I)*(inner ℝ x xi : ℂ)) * (f x : ℂ)
/-- In [dimension d](hyp:d), the [angular-frequency L2 Fourier transform](goal) of
[a square-integrable complex function](hyp:u) at [frequency xi](hyp:xi) evaluates
the L2 Fourier transform at xi divided by 2π. -/
def angularL2Fourier (u : Lp ℂ 2 (volume : Measure (Euclid d))) (xi : Euclid d) : ℂ :=
  (𝓕 u : Lp ℂ 2 (volume : Measure (Euclid d))) ((2*Real.pi)⁻¹ • xi)
/-- In [dimension d](hyp:d), the [Sobolev Fourier energy](goal) of
[a square-integrable complex function](hyp:u) at [order s](hyp:s) is the integral
of its squared angular Fourier magnitude weighted by (1 + squared frequency norm)
raised to s. -/
def sobolevFourierEnergy (s : ℝ) (u : Lp ℂ 2 (volume : Measure (Euclid d))) : ℝ :=
  ∫ xi, (1+‖xi‖^2)^s * ‖angularL2Fourier d u xi‖^2
/-- Real weighted-Fourier L2 elements; s≥0 is carried by the order parameter. -/
structure sobolev_bessel (s : {s : ℝ // 0 ≤ s}) where
  element : {u : Lp ℂ 2 (volume : Measure (Euclid d)) //
    (∀ᵐ x ∂(volume : Measure (Euclid d)), (u x).im = 0) ∧
    MemLp (fun xi => (1+‖xi‖^2)^(s.1/2) * ‖angularL2Fourier d u xi‖) 2 volume}
/-- In [dimension d](hyp:d), the [Sobolev norm](goal) of [a Sobolev element](hyp:u)
at [nonnegative order s](hyp:s) is the square root of its weighted angular Fourier energy. -/
def sobolevNorm (s : {s : ℝ // 0 ≤ s}) (u : sobolev_bessel d s) : ℝ :=
  Real.sqrt (sobolevFourierEnergy d s.1 u.element.1)
/-- In dimension d, at [nonnegative Sobolev order s](hyp:s),
if [the order exceeds half the dimension](hyp:hs), then
[each Sobolev element](hyp:u) [has exactly one continuous real representative
equal to it almost everywhere with respect to Lebesgue measure](goal). -/
lemma sobolevContinuous_exists (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1)
    (u : sobolev_bessel d s) : ∃! F : C(Euclid d, ℝ),
      ∀ᵐ x ∂(volume : Measure (Euclid d)), (F x : ℂ) = u.element.1 x := by
  have hw (xi : Euclid d) :
      ((1+‖xi‖^2)^(s.1/2))^2 = (1+‖xi‖^2)^s.1 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have hint := u.element.2.2.integrable_sq
  simp_rw [mul_pow, hw] at hint
  have hfinite : (∫⁻ xi, ENNReal.ofReal ((1+‖xi‖^2)^s.1) *
      ‖angularL2Fourier d u.element.1 xi‖ₑ^2) < ⊤ := by
    have h := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun xi =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))] at h
    convert h using 1
    apply lintegral_congr
    intro xi
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hdim : (Module.finrank ℝ (Euclid d) : ℝ) < 2*s.1 := by
    simp only [Euclid, finrank_euclideanSpace, Fintype.card_fin]
    linarith
  have hweight : Integrable (fun xi : Euclid d => (1+‖xi‖^2)^(-s.1)) volume := by
    convert (integrable_rpow_neg_one_add_norm_sq
      (μ := (volume : Measure (Euclid d))) hdim) using 1
    congr 1
    funext xi
    congr 1
    ring
  have hmeas : Measurable (angularL2Fourier d u.element.1) := by
    unfold angularL2Fourier
    fun_prop
  have hang := NativeFourier.MaternFourierPrerequisites.integrable_of_weighted_energy
    _ s.1 hmeas.aestronglyMeasurable hweight hfinite
  have hstandard := (integrable_comp_smul_iff volume
    (fun xi => (𝓕 u.element.1) xi) (by positivity : (2*Real.pi)⁻¹ ≠ 0)).mp hang
  obtain ⟨G, hG, _⟩ :=
    NativeFourier.MaternContinuousRepresentative.exists_complex_representative
      u.element.1 hstandard
  let F : C(Euclid d, ℝ) := ⟨fun x => (G x).re, by fun_prop⟩
  have hF : ∀ᵐ x ∂(volume : Measure (Euclid d)), (F x : ℂ) = u.element.1 x := by
    filter_upwards [hG, u.element.2.1] with x hx hreal
    change ((G x).re : ℂ) = u.element.1 x
    rw [hx]
    exact Complex.ext rfl (by simpa using hreal.symm)
  refine ⟨F, hF, ?_⟩
  intro H hH
  apply DFunLike.coe_injective
  apply Measure.eq_of_ae_eq (μ := (volume : Measure (Euclid d))) _ H.continuous F.continuous
  filter_upwards [hH, hF] with x hx hy
  exact Complex.ofReal_injective (hx.trans hy.symm)
/-- In [dimension d](hyp:d), at [nonnegative order s](hyp:s) that
[exceeds half the dimension](hyp:hs), the [continuous representative](goal) of
[a Sobolev element](hyp:u) is the unique continuous real function equal to it almost everywhere. -/
def sobolevContinuous (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1)
    (u : sobolev_bessel d s) : C(Euclid d, ℝ) :=
  Classical.choose (ExistsUnique.exists (sobolevContinuous_exists d s hs u))
/-- In [dimension d](hyp:d), for [nonnegative order s](hyp:s) that
[exceeds half the dimension](hyp:hs) and [a domain Omega](hyp:Omega), the
[restricted Sobolev space](goal) consists of functions on Omega that are restrictions
of continuous representatives of whole-space Sobolev elements. -/
def sobolevRestriction (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1)
    (Omega : Set (Euclid d)) : Set (Omega → ℝ) :=
  {f | ∃ u : sobolev_bessel d s, ∀ x : Omega, sobolevContinuous d s hs u x.1 = f x}
/-- In [dimension d](hyp:d), for [nonnegative order s](hyp:s) that
[exceeds half the dimension](hyp:hs), the [restriction norm](goal) of
[a function](hyp:f) on [a domain Omega](hyp:Omega) is the infimum of the Sobolev
norms of all whole-space elements whose continuous representatives extend that function. -/
def sobolevRestrictionNorm (s : {s : ℝ // 0 ≤ s}) (hs : (d : ℝ)/2 < s.1)
    (Omega : Set (Euclid d)) (f : Omega → ℝ) : ℝ :=
  sInf {t | ∃ u : sobolev_bessel d s, (∀ x : Omega, sobolevContinuous d s hs u x.1 = f x) ∧ t = sobolevNorm d s u}
/-- Closed counterpart of the entire source construction. Each singleton field
is fixed to an existing construction, so none supplies an arbitrary norm or version. -/
structure sobolev_bessel_counterpart (s : {s : ℝ // 0 ≤ s}) where
  carrier : {E : Type // E = sobolev_bessel d s}
  norm : {N : sobolev_bessel d s → ℝ // N = sobolevNorm d s}
  continuous : {C : ∀ hs : (d : ℝ)/2 < s.1, sobolev_bessel d s → C(Euclid d, ℝ) //
    C = sobolevContinuous d s}
  restriction : {F : ∀ hs : (d : ℝ)/2 < s.1, ∀ Omega : Set (Euclid d), Set (Omega → ℝ) //
    F = sobolevRestriction d s}
  restrictionNorm : {N : ∀ hs : (d : ℝ)/2 < s.1, ∀ Omega : Set (Euclid d), (Omega → ℝ) → ℝ //
    N = sobolevRestrictionNorm d s}
-- keep: Retain the canonical source-facing package of the actual Bessel, continuous-version and restriction objects; no replacement carrier is selected.
/-- In [dimension d](hyp:d), at [nonnegative order s](hyp:s), the [canonical
Sobolev package](goal) fixes the whole-space carrier, Fourier norm, continuous
representative, restriction space, and restriction norm to the constructions above. -/
def sobolevBesselCounterpart (s : {s : ℝ // 0 ≤ s}) : sobolev_bessel_counterpart d s :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
/-- In dimension d, at [nonnegative order s](hyp:s), for
[a Sobolev element](hyp:u), [the weighted squared angular Fourier magnitude
is integrable, and the squared Sobolev norm equals its Fourier energy](goal). -/
lemma sobolevNorm_sq (s : {s : ℝ // 0 ≤ s}) (u : sobolev_bessel d s) :
    Integrable (fun xi => (1+‖xi‖^2)^s.1 * ‖angularL2Fourier d u.element.1 xi‖^2) volume ∧
    (sobolevNorm d s u)^2 = sobolevFourierEnergy d s.1 u.element.1 := by
  have hweight (xi : Euclid d) :
      ((1 + ‖xi‖^2)^(s.1/2))^2 = (1 + ‖xi‖^2)^s.1 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    norm_num
  have hint := u.element.2.2.integrable_sq
  simp_rw [mul_pow, hweight] at hint
  refine ⟨hint, Real.sq_sqrt ?_⟩
  exact integral_nonneg (fun xi => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (sq_nonneg _))
/-- In [dimension d](hyp:d), the [stationary kernel assumption](goal) for
[a kernel profile](hyp:Phi) and [a spectral density](hyp:mu) requires
[continuity of the profile](step:1), [positive semidefiniteness of its difference kernel](step:2),
[measurability of the density](step:3), [strict positivity of the density everywhere](step:4),
[Lebesgue integrability of the density](step:5), and [the angular inverse Fourier
formula with normalization (2π) raised to minus d](step:6). -/
def assumption_ti_packet_kernel (Phi mu : Euclid d → ℝ) : Prop :=
  Continuous Phi ∧ IsKernelFun (fun x y => Phi (x-y)) ∧ Measurable mu ∧
  (∀ xi, 0 < mu xi) ∧
  Integrable mu (volume : Measure (Euclid d)) ∧
  ∀ x,
    (Phi x : ℂ) = (2*Real.pi : ℂ)^(-(d : ℤ)) *
      ∫ xi, Complex.exp (Complex.I*(inner ℝ x xi : ℂ)) * (mu xi : ℂ)
/-- In [dimension d](hyp:d), the [spectral decay assumption](goal) for
[a density](hyp:mu), [an exponent alpha](hyp:alpha), [a lower constant](hyp:cMinus),
and [an upper constant](hyp:cPlus) requires [alpha to exceed half the dimension](step:1),
[the lower constant to be positive](step:2), [the upper constant to be at least the
lower constant](step:3), and [the density to lie between these constants times
(1 + squared frequency norm) raised to minus alpha, at every frequency](step:4). -/
def assumption_ti_packet_spectrum (mu : Euclid d → ℝ) (alpha cMinus cPlus : ℝ) : Prop :=
  (d : ℝ)/2 < alpha ∧ 0 < cMinus ∧ cMinus ≤ cPlus ∧ ∀ xi,
    cMinus*(1+‖xi‖^2)^(-alpha) ≤ mu xi ∧ mu xi ≤ cPlus*(1+‖xi‖^2)^(-alpha)
/-- In [dimension d](hyp:d), the [design and domain assumption](goal) for
[a design measure](hyp:PX), [a domain Omega](hyp:Omega), [a density](hyp:pX),
[a lower bound](hyp:cX), and [an upper bound](hyp:CX) requires
[a bounded domain](step:1), [Lebesgue measurability up to null sets](step:2),
[nonempty interior](step:3), [a Lebesgue-null boundary](step:4),
[a positive lower bound](step:5), [an upper bound at least as large](step:6),
[a measurable density](step:7), [both density bounds throughout Omega](step:8),
and [the design measure of every measurable set to equal the density integral
over its intersection with Omega](step:9). -/
def assumption_ti_packet_domain (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (pX : Euclid d → ℝ) (cX CX : ℝ) : Prop :=
  Bornology.IsBounded Omega ∧ NullMeasurableSet Omega volume ∧ (interior Omega).Nonempty ∧
  volume (frontier Omega) = 0 ∧ 0 < cX ∧ cX ≤ CX ∧ Measurable pX ∧
  (∀ x ∈ Omega, cX ≤ pX x ∧ pX x ≤ CX) ∧
  ∀ A, MeasurableSet A → PX A = ∫⁻ x in A ∩ Omega, ENNReal.ofReal (pX x)
/-- In [dimension d](hyp:d), the [Sobolev design and domain assumption](goal) for
[a measure](hyp:PX), [a domain](hyp:Omega), [a density](hyp:pX),
[a lower bound](hyp:cX), and [an upper bound](hyp:CX) is precisely the bounded-domain
assumption with nonempty interior, null boundary, and the given measurable density
bounded between those constants and representing the measure on the domain. -/
def assumption_sobolev_as_propti_domain (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (pX : Euclid d → ℝ) (cX CX : ℝ) : Prop := assumption_ti_packet_domain d PX Omega pX cX CX
/-- In [dimension d](hyp:d), the [Sobolev kernel assumption](goal) for
[a profile](hyp:Phi), [a density](hyp:mu), [an order s](hyp:s),
[a lower spectral constant](hyp:cMinus), and [an upper spectral constant](hyp:cPlus)
requires [the continuous positive semidefinite stationary profile to be the
angular inverse Fourier transform of a positive measurable integrable density](step:1)
and [s to exceed half the dimension, with positive ordered constants bounding
that density above and below by multiples of (1 + squared frequency norm) raised
to minus s](step:2). -/
def assumption_sobolev_as_propti_kernel (Phi mu : Euclid d → ℝ) (s cMinus cPlus : ℝ) : Prop :=
  assumption_ti_packet_kernel d Phi mu ∧
  assumption_ti_packet_spectrum d mu s cMinus cPlus
/-- In [dimension d](hyp:d), for [a profile whose difference kernel is positive
semidefinite](hyp:Phi), the [whole-space native RKHS](goal) is the real RKHS
generated by that difference kernel. -/
abbrev WholeNative (Phi : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))] :=
  OfScalarKernel ℝ (fun x y => Phi (x-y))
/-- In [dimension d](hyp:d), for [a profile whose difference kernel is positive
semidefinite](hyp:Phi) and [a domain Omega](hyp:Omega), the [restricted native
space](goal) consists of functions on Omega admitting a pointwise extension in
the whole-space native RKHS. -/
def matern_rkhs (Phi : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (Omega : Set (Euclid d)) : Set (Omega → ℝ) :=
  {f | ∃ F : WholeNative d Phi, ∀ x : Omega, F x.1 = f x}
/-- In [dimension d](hyp:d), for [a profile whose difference kernel is positive
semidefinite](hyp:Phi), the [native restriction norm](goal) of [a function](hyp:f)
on [a domain Omega](hyp:Omega) is the infimum of the whole-space native RKHS
norms of all its pointwise extensions. -/
def nativeRestrictionNorm (Phi : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (Omega : Set (Euclid d)) (f : Omega → ℝ) : ℝ :=
  sInf {t | ∃ F : WholeNative d Phi, (∀ x : Omega, F x.1 = f x) ∧ t = ‖F‖}
/-- In [dimension d](hyp:d), the [Sobolev cube setting](goal) for [a design measure](hyp:PX),
[a domain Omega](hyp:Omega), [a kernel profile](hyp:Phi), [a density](hyp:mu),
[an order s](hyp:s), [a lower spectral constant](hyp:cMinus), and
[an upper spectral constant](hyp:cPlus) requires [Omega to be the open unit cube](step:1),
[the design measure to be the Euclidean image of the cube measure](step:2), and
[the profile and density to satisfy the Sobolev stationary kernel assumption
at that order with those spectral bounds](step:3). -/
def assumption_sobolev_cube_setting (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (Phi mu : Euclid d → ℝ) (s cMinus cPlus : ℝ) : Prop :=
  Omega = {x | ∀ j, x j ∈ Set.Ioo 0 1} ∧
  PX = (cubeMeasure d).map (cubeEuclid d) ∧
  assumption_sobolev_as_propti_kernel d Phi mu s cMinus cPlus
/-- In [dimension d](hyp:d), for [a domain Omega](hyp:Omega) and
[a function on Omega](hyp:f), the [continuous extension assumption](goal) asserts
that exactly one continuous real function on the closed unit cube agrees with
the function at every point of Omega that lies in that cube. -/
def assumption_pin_12 (Omega : Set (Euclid d)) (f : Omega → ℝ) : Prop :=
  ∃! F : C(({x : Euclid d | ∀ j, x j ∈ Set.Icc 0 1}), ℝ),
    ∀ x : Omega, ∀ hx : ∀ j, x.1 j ∈ Set.Icc 0 1, F ⟨x.1,hx⟩ = f x
/-- In [dimension d](hyp:d), the [periodic Fourier coefficient](goal) of
[a continuous real function](hyp:f) at [an integer lattice frequency](hyp:k)
is its cube integral against the complex exponential with phase minus 2π times
the inner product of frequency and position. -/
def periodicFourierCoefficient (f : C(Euclid d, ℝ)) (k : Fin d → ℤ) : ℂ :=
  ∫ x : Cube d, (f (cubeEuclid d x) : ℂ) *
    Complex.exp (-2*Real.pi*Complex.I*(∑ j, (k j : ℝ)*(x j : ℝ) : ℝ)) ∂cubeMeasure d
/-- In [dimension d](hyp:d), the [periodic Sobolev space](goal) of [order s](hyp:s)
consists of continuous real functions that [are invariant under every integer
translation](step:1) and [have summable squared Fourier coefficients weighted
by (1 + 4π² times squared lattice frequency) raised to s](step:2). -/
def periodic_sobolev_space (s : ℝ) : Set C(Euclid d, ℝ) :=
  {f | (∀ x (z : Fin d → ℤ), f (x+WithLp.toLp 2 (fun j => (z j : ℝ))) = f x) ∧
    Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^s * ‖periodicFourierCoefficient d f k‖^2)}
/-- In [dimension d](hyp:d), the [periodic Sobolev norm](goal) of
[a continuous real function](hyp:f) at [order s](hyp:s) is the square root of
the sum of its squared Fourier coefficients weighted by (1 + 4π² times squared
lattice frequency) raised to s. -/
def periodicNorm (s : ℝ) (f : C(Euclid d, ℝ)) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ,
    (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^s * ‖periodicFourierCoefficient d f k‖^2)
/-- In [dimension d](hyp:d), the [periodic Sobolev membership assumption](goal)
for [a continuous real function](hyp:f) at [order s](hyp:s) requires integer-periodicity
and summability of its squared Fourier coefficients with the order-s Sobolev weights. -/
def assumption_pin_23 (s : ℝ) (f : C(Euclid d, ℝ)) : Prop := f ∈ periodic_sobolev_space d s

/-- In dimension d, for [a profile with a positive semidefinite whole-space difference kernel](hyp:Phi),
[evaluating that kernel at the Euclidean images of cube points gives a positive
semidefinite kernel on the cube](goal). -/
lemma cubeNative_positive (Phi : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))] :
    IsKernelFun (fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y)) := by
  have hK := Fact.out (p := IsKernelFun (fun x y => Phi (x-y)))
  refine ⟨fun x y => hK.conj_symm (cubeEuclid d x) (cubeEuclid d y), ?_⟩
  intro n x a
  exact hK.re_sum_nonneg n (fun i => cubeEuclid d (x i)) a
/-- In [dimension d](hyp:d), for [a profile with a positive semidefinite difference
kernel](hyp:Phi), the [cube native RKHS](goal) is constructed by
[equipping the kernel evaluated at Euclidean images of cube points with its
positive semidefiniteness guarantee](step:1) and [taking the real RKHS generated
by that kernel](step:2). -/
abbrev CubeNativeH (Phi : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))] :=
  letI : Fact (IsKernelFun (fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y))) :=
    ⟨cubeNative_positive d Phi⟩
  OfScalarKernel ℝ (fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y))
/-- In dimension d, for [a profile with a positive semidefinite difference kernel](hyp:Phi),
if [the profile is continuous](hyp:hc), then [its cube native RKHS is separable,
has a continuous kernel, and has exact supremum square-root diagonal bound
equal to the square root of the profile at zero](goal). -/
lemma cubeNative_setup (Phi : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (hc : Continuous Phi) : assumption_rkhs_setup (CubeNativeH d Phi) (Real.sqrt (Phi 0)) := by
  letI : Fact (IsKernelFun (fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y))) :=
    ⟨cubeNative_positive d Phi⟩
  have hkernel : scalarKernel (CubeNativeH d Phi) =
      (fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y)) :=
    scalarKernel_ofScalarKernel _
  have hmap : Continuous (cubeEuclid d) := by
    unfold cubeEuclid
    fun_prop
  have hcont : Continuous (fun xy : Cube d × Cube d =>
      Phi (cubeEuclid d xy.1-cubeEuclid d xy.2)) :=
    hc.comp ((hmap.comp continuous_fst).sub (hmap.comp continuous_snd))
  have hmercer : IsMercerKernel ℝ
      (fun x y : Cube d => Phi (cubeEuclid d x-cubeEuclid d y)) :=
    ⟨hcont, cubeNative_positive d Phi⟩
  refine ⟨⟨separableSpace_of_mercer hmercer hkernel⟩, ?_, Real.sqrt_nonneg _, ?_, ?_⟩
  · simpa only [hkernel] using hcont
  · intro x
    simp only [hkernel, sub_self, le_refl]
  · simp only [hkernel, sub_self]
    exact (ciSup_const (ι := Cube d)).symm
/-- For [a real exponent t](hyp:t), if [t exceeds one half](hyp:ht), then [the weights (1 + n²) raised to minus t
are summable over all integers n](goal). -/
lemma periodic_integer_weight_summable (t : ℝ) (ht : 1 / 2 < t) :
    Summable (fun n : ℤ => (1 + (n : ℝ)^2)^(-t)) := by
  have ht0 : 0 < t := by linarith
  have hbase := Real.summable_abs_int_rpow (by linarith : 1 < 2*t)
  let g : ℤ → ℝ := fun n => if n=0 then 1 else |(n:ℝ)|^(-(2*t))
  have hg : Summable g := by
    have he : g = Function.update (fun n : ℤ => |(n:ℝ)|^(-(2*t))) 0 1 := by
      funext n
      simp only [g, Function.update_apply]
    rw [he]
    exact hbase.update 0 1
  apply hg.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  by_cases hn : n=0
  · simp [g, hn]
  · have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hpos : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero hnR
    have hb : (1+(n:ℝ)^2)^(-t) ≤ ((n:ℝ)^2)^(-t) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
    have he : ((n:ℝ)^2)^(-t) = |(n:ℝ)|^(-(2*t)) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    simpa only [g, if_neg hn, he] using hb

/-- If [the integer-indexed weights f have a finite sum](hyp:hf) and
[every weight is nonnegative](hyp:hpos), [their coordinatewise products
have a finite sum over the d-dimensional integer lattice](goal). -/
lemma periodic_product_summable (d : ℕ) (f : ℤ → ℝ) (hf : Summable f)
    (hpos : ∀ n, 0 ≤ f n) :
    Summable (fun k : Fin d → ℤ => ∏ j, f (k j)) := by
  induction d with
  | zero => exact .of_finite
  | succ d ih =>
    have hprod := ih.mul_of_nonneg hf
      (fun k => Finset.prod_nonneg (fun j _ => hpos (k j))) hpos
    have hpull := (Fin.succFunEquiv ℤ d).summable_iff.mpr hprod
    convert hpull using 1
    funext k
    simp only [Function.comp_apply, Fin.succFunEquiv_apply, Fin.prod_univ_castSucc]
    rfl

/-- If [the dimension d is positive](hyp:hd) and [s is positive](hyp:hs),
[at every integer lattice vector k, the weight (1 + 4π² ∑ⱼ kⱼ²) raised to −s
is at most the product of (1 + kⱼ²) raised to −s/d over its coordinates](goal). -/
lemma periodic_weight_le_product {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (k : Fin d → ℤ) :
    (1 + 4 * Real.pi^2 * ∑ j, (k j : ℝ)^2)^(-s) ≤
      ∏ j, (1 + (k j : ℝ)^2)^(-(s / d)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let B : ℝ := 1 + ∑ j, (k j : ℝ)^2
  let P : ℝ := ∏ j, (1 + (k j : ℝ)^2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hP : 0 < P := Finset.prod_pos (fun j _ => by positivity)
  have hPB : P ≤ B^d := by
    calc
      P ≤ ∏ _j : Fin d, B := Finset.prod_le_prod
        (fun j _ => by positivity)
        (fun j _ => by
          dsimp [B]
          have h := Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ))
            (Finset.mem_univ j)
          linarith)
      _ = B^d := by simp
  have hexp : (d : ℝ) * (-(s / d)) = -s := by field_simp
  have hscale : (B^d)^(-(s / d)) = B^(-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, hexp]
  have hcomp := Real.rpow_le_rpow_of_nonpos hP hPB (neg_nonpos.mpr (div_nonneg hs.le (Nat.cast_nonneg d)))
  rw [hscale] at hcomp
  have hpi : 1 ≤ 4 * Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hBfull : B ≤ 1 + 4 * Real.pi^2 * ∑ j, (k j : ℝ)^2 := by
    dsimp [B]
    nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (k j : ℝ))]
  calc
    _ ≤ B^(-s) := Real.rpow_le_rpow_of_nonpos hB hBfull (by linarith)
    _ ≤ P^(-(s / d)) := hcomp
    _ = _ := (Real.finsetProd_rpow Finset.univ (fun j => 1+(k j : ℝ)^2)
      (fun j _ => by positivity) _).symm

/-- In [dimension d](hyp:d), for [a real order s](hyp:s), if [s exceeds half the dimension](hyp:hs),
[the weights (1 + 4π² ∑ⱼ kⱼ²) raised to −s have a finite sum over the
d-dimensional integer lattice](goal). -/
lemma periodic_weight_summable (d : ℕ) (s : ℝ) (hs : (d : ℝ)/2 < s) :
    Summable (fun k : Fin d → ℤ =>
      (1 + 4 * Real.pi^2 * ∑ j, (k j : ℝ)^2)^(-s)) := by
  by_cases hd : 0 < d
  ·
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hs0 : 0 < s := by linarith
    have ht : 1 / 2 < s / d := (lt_div_iff₀ hdR).mpr (by linarith)
    have hprod := periodic_product_summable d _ (periodic_integer_weight_summable (s/d) ht)
      (fun n => Real.rpow_nonneg (by positivity) _)
    apply hprod.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact periodic_weight_le_product hd s hs0 k
  · have : d = 0 := by omega
    subst d
    exact .of_finite

/-- In [dimension d](hyp:d), the [periodic Sobolev kernel](goal) at [order s](hyp:s)
and [two cube points](hyp:x,y) is the integer-lattice sum of the cosine of 2π
times the frequency-position difference inner product, weighted by
(1 + 4π² times squared lattice frequency) raised to minus s. -/
def periodicKernel (s : ℝ) (x y : Cube d) : ℝ :=
  ∑' k : Fin d → ℤ, (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(-s) *
    Real.cos (2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(y j : ℝ)))
/-- For [an indexed family of real kernels](hyp:K), if [every member is positive
semidefinite](hyp:hK) and [the family is summable at each pair of points](hyp:hs),
then [its pointwise sum is a positive semidefinite kernel](goal). -/
lemma periodic_isKernelFun_tsum {I X : Type*} (K : I → X → X → ℝ)
    (hK : ∀ i, IsKernelFun (K i)) (hs : ∀ x y, Summable (fun i => K i x y)) :
    IsKernelFun (fun x y => ∑' i, K i x y) := by
  constructor
  · intro x y
    simp only [starRingEnd_apply, star_trivial]
    exact tsum_congr (fun i => (hK i).conj_symm x y)
  · intro n x a
    simp only [RCLike.re_to_real, starRingEnd_apply, star_trivial]
    have hsum : HasSum (fun k => ∑ i, ∑ j, a i * a j * K k (x i) (x j))
        (∑ i, ∑ j, a i * a j * ∑' k, K k (x i) (x j)) := by
      apply hasSum_sum
      intro i hi
      apply hasSum_sum
      intro j hj
      exact (hs (x i) (x j)).hasSum.mul_left (a i * a j)
    rw [← hsum.tsum_eq]
    exact tsum_nonneg (fun i => by
      simpa only [RCLike.re_to_real, starRingEnd_apply, star_trivial]
        using (hK i).re_sum_nonneg n x a)
/-- In dimension d, for [an integer lattice frequency](hyp:k), [the cosine of 2π times the inner
product of that frequency with the difference of two cube points is a positive
semidefinite kernel](goal). -/
lemma periodic_cosine_positive (k : Fin d → ℤ) :
    IsKernelFun (fun x y : Cube d =>
      Real.cos (2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(y j : ℝ)))) := by
  let phase (x : Cube d) := 2*Real.pi*∑ j, (k j : ℝ)*(x j : ℝ)
  let feature (x : Cube d) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.cos (phase x), Real.sin (phase x)]
  have hphase (x y : Cube d) :
      2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(y j : ℝ)) = phase x - phase y := by
    simp only [phase, mul_sub, Finset.sum_sub_distrib, mul_sub]
  have hfeature : featureKernel ℝ feature = (fun x y : Cube d =>
      Real.cos (2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(y j : ℝ)))) := by
    funext x y
    rw [hphase, Real.cos_sub]
    simp [featureKernel, feature, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [← hfeature]
  exact isKernelFun_featureKernel feature
/-- In dimension d, for [a real order s](hyp:s), if [s exceeds half the
dimension](hyp:hs), then at [two cube points](hyp:x,y), [the Sobolev-weighted cosine
terms defining the periodic kernel are summable over the integer lattice](goal). -/
lemma periodic_terms_summable (s : ℝ) (hs : (d : ℝ)/2 < s) (x y : Cube d) :
    Summable (fun k : Fin d → ℤ => (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(-s) *
      Real.cos (2*Real.pi*∑ j, (k j : ℝ)*((x j : ℝ)-(y j : ℝ)))) := by
  have hw := periodic_weight_summable d s hs
  apply hw.of_norm_bounded
  intro k
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
    (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_one _)
/-- In dimension d, for [a real order s](hyp:s), if [s exceeds half the dimension](hyp:hs), then [the periodic Sobolev kernel
is positive semidefinite](goal). -/
lemma periodicKernel_positive (s : ℝ) (hs : (d : ℝ)/2 < s) : IsKernelFun (periodicKernel d s) := by
  apply periodic_isKernelFun_tsum
  · intro k
    have hzero := isKernelFun_featureKernel (𝕜 := ℝ) (fun _ : Cube d => (0 : ℝ))
    simpa only [featureKernel, inner_zero_right, mul_zero, add_zero,
      RCLike.ofReal_real_eq_id, id_eq] using
      (periodic_cosine_positive d k).add_smul hzero
        (Real.rpow_nonneg (by positivity) (-s)) (show (0 : ℝ) ≤ 0 from le_rfl)
  · exact periodic_terms_summable d s hs
/-- In [dimension d](hyp:d), for [order s](hyp:s) that [exceeds half the dimension](hyp:hs),
the [periodic native RKHS](goal) is constructed by [equipping the periodic Sobolev
kernel with its positive semidefiniteness guarantee](step:1) and [taking the real
RKHS generated by that kernel](step:2). -/
abbrev PeriodicH (s : ℝ) (hs : (d : ℝ)/2 < s) :=
  letI : Fact (IsKernelFun (periodicKernel d s)) := ⟨periodicKernel_positive d s hs⟩
  OfScalarKernel ℝ (periodicKernel d s)
/-- In dimension d, for [a real Sobolev order s](hyp:s), if [s exceeds
half the dimension](hyp:hs), then [the periodic Sobolev kernel is jointly
continuous in its two cube arguments](goal). -/
@[fun_prop] lemma periodicKernel_continuous (s : ℝ) (hs : (d : ℝ)/2 < s) :
    Continuous (fun xy : Cube d × Cube d => periodicKernel d s xy.1 xy.2) := by
  apply continuous_tsum (u := fun k : Fin d → ℤ =>
    (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(-s))
  · intro k
    fun_prop
  · exact periodic_weight_summable d s hs
  · intro k xy
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
      (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_one _)
/-- In dimension d, for [a real Sobolev order s](hyp:s), if [s exceeds
half the dimension](hyp:hs), then [the periodic native RKHS is separable and has
a continuous kernel, with a nonnegative bound on the square-root diagonal kernel
values equal to their supremum](goal). -/
lemma periodic_setup (s : ℝ) (hs : (d : ℝ)/2 < s) :
    ∃ kappa : ℝ, assumption_rkhs_setup (PeriodicH d s hs) kappa := by
  letI : Fact (IsKernelFun (periodicKernel d s)) := ⟨periodicKernel_positive d s hs⟩
  have hkernel : scalarKernel (PeriodicH d s hs) = periodicKernel d s :=
    scalarKernel_ofScalarKernel _
  have hcont := periodicKernel_continuous d s hs
  have hmercer : IsMercerKernel ℝ (periodicKernel d s) :=
    ⟨hcont, periodicKernel_positive d s hs⟩
  have hdiag (x : Cube d) : periodicKernel d s x x =
      ∑' k : Fin d → ℤ, (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(-s) := by
    simp only [periodicKernel, sub_self, mul_zero, Finset.sum_const_zero,
      Real.cos_zero, mul_one]
  refine ⟨Real.sqrt (∑' k : Fin d → ℤ,
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(-s)),
    ⟨separableSpace_of_mercer hmercer hkernel⟩, ?_, Real.sqrt_nonneg _, ?_, ?_⟩
  · simpa only [hkernel] using hcont
  · intro x
    rw [hkernel, hdiag]
  · simp only [hkernel, hdiag]
    exact (ciSup_const (ι := Cube d)).symm
/-- In [dimension d](hyp:d), for [a real Sobolev order s](hyp:s) that [exceeds
half the dimension](hyp:hs), the [periodic diagonal kernel bound](goal) is a
chosen nonnegative bound equal to the supremum of the square-root diagonal
kernel values of the periodic native RKHS. -/
def periodicKappa (s : ℝ) (hs : (d : ℝ)/2 < s) : ℝ := Classical.choose (periodic_setup d s hs)
/-- In dimension d, for [a real Sobolev order s](hyp:s), if [s exceeds
half the dimension](hyp:hs), then [the periodic native RKHS is separable, its
kernel is continuous, and the chosen periodic diagonal kernel bound is
nonnegative, bounds every square-root diagonal kernel value, and equals their
supremum](goal). -/
lemma periodicKappa_setup (s : ℝ) (hs : (d : ℝ)/2 < s) :
    assumption_rkhs_setup (PeriodicH d s hs) (periodicKappa d s hs) := by
  exact Classical.choose_spec (periodic_setup d s hs)
/-- In [dimension d](hyp:d), for [a covariate measure](hyp:PX), [a domain](hyp:Omega),
[a class of real functions on that domain](hyp:F), [a function assigning their
restriction norm](hyp:normH), and [a real exponent p](hyp:p), the
[restriction localization condition](goal) requires the existence of
[a positive scale threshold τ₀](step:1), [a positive L² lower constant c₂](step:2),
[a positive L² upper constant C₂](step:3), [a positive L¹ lower constant c₁](step:4),
[a positive L¹ upper constant C₁](step:5), and [a positive supremum-norm upper
constant Cᵢ](step:6), such that [at every scale τ with 0 < τ ≤ τ₀, the class
contains a measurable function with restriction norm at most one, population
L² norm between c₂τ and C₂τ, population L¹ norm between c₁τ^(1+p) and C₁τ^(1+p),
and essential supremum at most Cᵢτ^(1−p), all population norms being taken under
the covariate measure restricted to the domain](step:7). -/
def restrictionLocalization (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (F : Set (Omega → ℝ)) (normH : (Omega → ℝ) → ℝ) (p : ℝ) : Prop :=
  ∃ tau0 c2 C2 c1 C1 Ci : ℝ, 0 < tau0 ∧ 0 < c2 ∧ 0 < C2 ∧ 0 < c1 ∧ 0 < C1 ∧ 0 < Ci ∧
    ∀ tau : ℝ, 0 < tau → tau ≤ tau0 → ∃ h ∈ F,
      normH h ≤ 1 ∧ Measurable h ∧
      c2*tau ≤ populationNorm (PX.comap Subtype.val) 2 h ∧
      normBound (PX.comap Subtype.val) 2 h (C2*tau) ∧
      c1*tau^(1+p) ≤ populationNorm (PX.comap Subtype.val) 1 h ∧
      normBound (PX.comap Subtype.val) 1 h (C1*tau^(1+p)) ∧
      normBound (PX.comap Subtype.val) ⊤ h (Ci*tau^(1-p))
/-- In [dimension d](hyp:d), for [a covariate measure](hyp:PX), [a domain](hyp:Omega),
[a class of real functions on that domain](hyp:F), [a function assigning their
restriction norm](hyp:normH), and [a real exponent p](hyp:p), the
[restriction tiling condition](goal) requires the existence of
[a positive scale threshold τ₀](step:1), [a positive function-count constant cN](step:2),
[a positive squared-norm constant CH](step:3), [a positive L² lower constant c₂](step:4),
[a positive L² upper constant C₂](step:5), [a positive L¹ lower constant c₁](step:6),
[a positive L¹ upper constant C₁](step:7), and [a positive supremum-norm upper
constant Cᵢ](step:8), such that [at every scale τ with 0 < τ ≤ τ₀, there are N ≥
cNτ^(−2p) measurable functions in the class, each with restriction norm at most
one, population L² norm between c₂τ and C₂τ, population L¹ norm between
c₁τ^(1+p) and C₁τ^(1+p), and essential supremum at most Cᵢτ^(1−p); distinct
functions have supports intersecting only on a set of measure zero, and every
real linear combination has squared restriction norm at most CH times the sum
of its squared coefficients, with all population norms and null sets measured
under the covariate measure restricted to the domain](step:9). -/
def restrictionTiling (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (F : Set (Omega → ℝ)) (normH : (Omega → ℝ) → ℝ) (p : ℝ) : Prop :=
  ∃ tau0 cN CH c2 C2 c1 C1 Ci : ℝ, 0 < tau0 ∧ 0 < cN ∧ 0 < CH ∧
    0 < c2 ∧ 0 < C2 ∧ 0 < c1 ∧ 0 < C1 ∧ 0 < Ci ∧
    ∀ tau : ℝ, 0 < tau → tau ≤ tau0 → ∃ N : ℕ, ∃ h : Fin N → Omega → ℝ,
      cN*tau^(-2*p) ≤ N ∧
      (∀ k, h k ∈ F ∧ normH (h k) ≤ 1 ∧ Measurable (h k) ∧
        c2*tau ≤ populationNorm (PX.comap Subtype.val) 2 (h k) ∧
        normBound (PX.comap Subtype.val) 2 (h k) (C2*tau) ∧
        c1*tau^(1+p) ≤ populationNorm (PX.comap Subtype.val) 1 (h k) ∧
        normBound (PX.comap Subtype.val) 1 (h k) (C1*tau^(1+p)) ∧
        normBound (PX.comap Subtype.val) ⊤ (h k) (Ci*tau^(1-p))) ∧
      (∀ j k, j ≠ k → (PX.comap Subtype.val) {x | h j x ≠ 0 ∧ h k x ≠ 0} = 0) ∧
      ∀ b : Fin N → ℝ, normH (fun x => ∑ k, b k*h k x)^2 ≤ CH*∑ k, b k^2

/-- In [dimension d](hyp:d), for [a profile defining a positive semidefinite
difference kernel](hyp:Phi), [a covariate measure](hyp:PX), [a domain](hyp:Omega),
and [a real smoothness parameter α](hyp:alpha), the [uniform restricted-bump
condition](goal) requires the existence of [a positive dilation threshold ε₀](step:1),
[a positive L² lower constant c₂](step:2), [a positive L² upper constant C₂](step:3),
[a positive L¹ lower constant c₁](step:4), [a positive L¹ upper constant C₁](step:5),
[a positive supremum-norm upper constant Cᵢ](step:6), [a positive norm-comparison
lower constant cr](step:7), and [a positive norm-comparison upper constant Cr](step:8),
such that [at every dilation ε with 0 < ε ≤ ε₀, the restricted native RKHS
contains a measurable function with native restriction norm at most one,
population L² norm between c₂ε^α and C₂ε^α, population L¹ norm between
c₁ε^(α+d/2) and C₁ε^(α+d/2), and essential supremum at most Cᵢε^(α−d/2), whose
L¹ norm is also between cr and Cr times its L² norm raised to 1+d/(2α), with
all population norms taken under the covariate measure restricted to the
domain](step:9). -/
def assumption_pin_35 (Phi : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))]
    (PX : Measure (Euclid d)) (Omega : Set (Euclid d)) (alpha : ℝ) : Prop :=
    ∃ eps0 c2 C2 c1 C1 Ci cr Cr : ℝ,
      0 < eps0 ∧ 0 < c2 ∧ 0 < C2 ∧ 0 < c1 ∧ 0 < C1 ∧ 0 < Ci ∧ 0 < cr ∧ 0 < Cr ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ eps0 → ∃ h ∈ matern_rkhs d Phi Omega,
        nativeRestrictionNorm d Phi Omega h ≤ 1 ∧ Measurable h ∧
        c2*eps^alpha ≤ populationNorm (PX.comap Subtype.val) 2 h ∧
        normBound (PX.comap Subtype.val) 2 h (C2*eps^alpha) ∧
        c1*eps^(alpha+(d : ℝ)/2) ≤ populationNorm (PX.comap Subtype.val) 1 h ∧
        normBound (PX.comap Subtype.val) 1 h (C1*eps^(alpha+(d : ℝ)/2)) ∧
        normBound (PX.comap Subtype.val) ⊤ h (Ci*eps^(alpha-(d : ℝ)/2)) ∧
        cr*populationNorm (PX.comap Subtype.val) 2 h^(1+(d : ℝ)/(2*alpha)) ≤
          populationNorm (PX.comap Subtype.val) 1 h ∧
        populationNorm (PX.comap Subtype.val) 1 h ≤
          Cr*populationNorm (PX.comap Subtype.val) 2 h^(1+(d : ℝ)/(2*alpha))

end
end Papers.CateLrNov22.Prior
