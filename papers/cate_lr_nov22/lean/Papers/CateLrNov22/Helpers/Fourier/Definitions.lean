module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.SobolevDefinitions

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- @env: S4
variable (d : ℕ)

/-- In [dimension d](hyp:d), the [spectral-density relation](goal) between
[a real translation profile](hyp:Phi) and [a real frequency density](hyp:mu) requires
[the profile to be continuous](step:1), [its difference kernel to be positive
semidefinite](step:2), [the density to be strictly positive everywhere](step:3),
[the density to be Lebesgue integrable](step:4), and [the profile to equal the
inverse angular Fourier integral of the density, with normalization (2π) to
the power minus d](step:5). -/
def tiSpectralDensity (d : ℕ) (Phi mu : Euclid d → ℝ) : Prop :=
  Continuous Phi ∧ -- @realizes \Phi(continuous real translation profile)
  IsKernelFun (fun x y => Phi (x-y)) ∧ -- @realizes K(positive-semidefinite difference kernel on the whole Euclidean space)
  (∀ xi, 0 < mu xi) ∧ -- @realizes \mu(strictly positive density at every frequency)
  Integrable mu (volume : Measure (Euclid d)) ∧ -- @realizes \mu(Lebesgue-integrable spectral density)
  ∀ x, (Phi x : ℂ) = (2*Real.pi : ℂ)^(-(d : ℤ)) *
    ∫ xi, Complex.exp (Complex.I*(inner ℝ x xi : ℂ)) * (mu xi : ℂ) -- @realizes \Phi(angular inverse Fourier formula)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_ti_packet_kernel
-- @node: ass:ti-kernel
/-- The [translation-invariant kernel assumption](goal) is the spectral-density
relation requiring a continuous profile, a positive semidefinite difference kernel,
an everywhere positive integrable density, and the normalized inverse angular Fourier formula. -/
def Assumptions.tiKernel := tiSpectralDensity

-- PRIOR: Papers.CateLrNov22.Prior.assumption_sobolev_as_propti_kernel
-- @node: ass:sobolev-kernel
/-- In [dimension d](hyp:d), the [Sobolev kernel assumption](goal) for
[a translation profile](hyp:Phi), [a spectral density](hyp:mu), [an order s](hyp:s),
[a lower constant](hyp:cm), and [an upper constant](hyp:cp) requires
[the spectral-density relation](step:1) and [an order above half the dimension,
a positive lower constant, an upper constant at least as large, and density bounds
given by these constants times (1 + squared frequency norm) to the power minus s](step:2). -/
def Assumptions.sobolevKernel (d : ℕ) (Phi mu : Euclid d → ℝ) (s cm cp : ℝ) : Prop :=
  tiSpectralDensity d Phi mu ∧ Prior.assumption_ti_packet_spectrum d mu s cm cp

-- PRIOR: Papers.CateLrNov22.Prior.assumption_sobolev_cube_setting
-- @node: ass:sobolev-cube-setting
/-- In [dimension d](hyp:d), the [Sobolev cube setting](goal) for
[a design measure](hyp:PX), [a domain](hyp:Omega), [a translation profile](hyp:Phi),
[a spectral density](hyp:mu), [an order s](hyp:s), [a lower spectral constant](hyp:cm),
and [an upper spectral constant](hyp:cp) requires [the domain to be the open unit
cube](step:1), [the design to be the uniform cube measure mapped into Euclidean
space](step:2), and [the Sobolev kernel assumption with these parameters](step:3). -/
def Assumptions.sobolevCubeSetting (d : ℕ) (PX : Measure (Euclid d))
    (Omega : Set (Euclid d)) (Phi mu : Euclid d → ℝ) (s cm cp : ℝ) : Prop :=
  Omega = {x | ∀ j, x j ∈ Set.Ioo 0 1} ∧
  PX = (cubeMeasure d).map (cubeEuclid d) ∧
  Assumptions.sobolevKernel d Phi mu s cm cp

-- PRIOR: Papers.CateLrNov22.Prior.angularFourier
-- @node: def:fourier-conventions
/-- In [dimension d](hyp:d), the [Fourier conventions](goal) collect the angular
Fourier transform, the spectral-density relation, and the space of real Schwartz functions. -/
def fourierConventions (d : ℕ) :=
  (Prior.angularFourier d, tiSpectralDensity d, SchwartzMap (Euclid d) ℝ) -- @realizes \widehat f(actual angular-frequency Fourier integral with no unitary prefactor)

/-- In [dimension d](hyp:d), at [nonnegative order s](hyp:s) on [a domain](hyp:Omega),
the [Sobolev restriction construction](goal) uses [pointwise functions, restrictions
of continuous Sobolev representatives, and their infimum extension norm when s
exceeds half the dimension](step:1); [at lower orders it uses real L2 classes,
restrictions equal almost everywhere to whole-space Sobolev elements, and the
infimum of their extension norms](step:2). -/
def sobolevRestrictionConstruction (d : ℕ) (s : {s : ℝ // 0 ≤ s})
    (Omega : Set (Euclid d)) : Σ E : Type, Set E × (E → ℝ) :=
  if hs : (d : ℝ)/2 < s.1 then
    ⟨Omega → ℝ, Prior.sobolevRestriction d s hs Omega,
      Prior.sobolevRestrictionNorm d s hs Omega⟩
  else
    ⟨Lp ℝ 2 (volume.restrict Omega),
      {f | ∃ u : Prior.sobolev_bessel d s,
        ∀ᵐ x ∂(volume.restrict Omega), (u.element.1 x).re = f x},
      fun f => sInf {t | ∃ u : Prior.sobolev_bessel d s,
        (∀ᵐ x ∂(volume.restrict Omega), (u.element.1 x).re = f x) ∧
          t = Prior.sobolevNorm d s u}⟩

/-- In [dimension d](hyp:d), at [nonnegative order s](hyp:s), the [carrier for
Sobolev restrictions](goal) on [a domain](hyp:Omega) consists of pointwise real
functions when s exceeds half the dimension, and real L2 classes otherwise. -/
def sobolevRestrictionCarrier (d : ℕ) (s : {s : ℝ // 0 ≤ s})
    (Omega : Set (Euclid d)) : Type :=
  (sobolevRestrictionConstruction d s Omega).1

/-- In [dimension d](hyp:d), at [nonnegative order s](hyp:s), the [Sobolev
restriction space](goal) on [a domain](hyp:Omega) consists of restrictions of
whole-space Sobolev elements, interpreted pointwise through their continuous
representatives above half the dimension and up to almost-everywhere equality otherwise. -/
def sobolevRestrictionAll (d : ℕ) (s : {s : ℝ // 0 ≤ s}) (Omega : Set (Euclid d)) :
    Set (sobolevRestrictionCarrier d s Omega) := -- @realizes H^s(\Omega)(pointwise continuous restrictions for s>d/2; a.e. restrictions for 0≤s≤d/2)
  (sobolevRestrictionConstruction d s Omega).2.1

/-- In [dimension d](hyp:d), at [nonnegative order s](hyp:s) on [a domain](hyp:Omega),
the [restriction norm](goal) of [a member of the Sobolev restriction space](hyp:f)
is the infimum of the whole-space Sobolev norms of its extensions, using pointwise
continuous representatives above half the dimension and almost-everywhere equality otherwise. -/
def sobolevRestrictionNormAll (d : ℕ) (s : {s : ℝ // 0 ≤ s}) (Omega : Set (Euclid d))
    (f : {f : sobolevRestrictionCarrier d s Omega // f ∈ sobolevRestrictionAll d s Omega}) : ℝ :=
  (sobolevRestrictionConstruction d s Omega).2.2 f.1

/-- The [whole-space Sobolev elements](goal) are real L2 classes whose angular
Fourier transforms have finite squared energy weighted by
(1 + squared frequency norm) raised to the nonnegative Sobolev order. -/
abbrev sobolevElement := @Prior.sobolev_bessel -- @realizes H^s(\R^d)(real L2 classes with finite weighted angular Fourier energy)

/-- The complete Sobolev construction: the Prior carrier, Fourier norm, unique continuous
representative and continuous restrictions, together with restrictions at every nonnegative order.
All components are fixed constructions, rather than additional choices or hypotheses. -/
-- PRIOR: Papers.CateLrNov22.Prior.sobolev_bessel_counterpart
-- @node: def:sobolev-bessel
structure sobolevBessel (d : ℕ) (s : {s : ℝ // 0 ≤ s}) extends
    Prior.sobolev_bessel_counterpart d s where
  restrictionAll : {F : ∀ Omega : Set (Euclid d), Set (sobolevRestrictionCarrier d s Omega) //
    F = sobolevRestrictionAll d s} -- @realizes H^s(\Omega)(continuous restrictions pointwise above d/2, with their infimum extension norm; a.e. restrictions only at lower orders)
  restrictionNormAll : {N : ∀ Omega : Set (Euclid d),
      {f : sobolevRestrictionCarrier d s Omega // f ∈ sobolevRestrictionAll d s Omega} → ℝ //
    N = sobolevRestrictionNormAll d s}

/-- In [dimension d](hyp:d), at [nonnegative order s](hyp:s), the [canonical Sobolev
construction](goal) combines [the whole-space carrier, Fourier norm, continuous
representatives, and continuous restrictions](step:1) with [the restriction spaces
at every nonnegative order](step:2) and [their infimum extension norms](step:3). -/
-- keep: Shows that the Sobolev-space package of def:sobolev-bessel is realized by the existing constructions.
def sobolevBesselConstruction (d : ℕ) (s : {s : ℝ // 0 ≤ s}) : sobolevBessel d s :=
  { __ := Prior.sobolevBesselCounterpart d s
    restrictionAll := ⟨sobolevRestrictionAll d s, rfl⟩
    restrictionNormAll := ⟨sobolevRestrictionNormAll d s, rfl⟩ }

/-- The [whole-space Sobolev norm](goal) is the square root of the weighted
angular Fourier energy of a Sobolev element. -/
abbrev sobolevNorm := @Prior.sobolevNorm
/-- The [continuous Sobolev restriction norm](goal) is the infimum of the norms
of whole-space Sobolev elements whose continuous representatives extend the
given function on the domain, at orders above half the dimension. -/
abbrev sobolevRestrictionNorm := @Prior.sobolevRestrictionNorm

-- PRIOR: Papers.CateLrNov22.Prior.PeriodicH
-- @node: def:periodic-sobolev
/-- The [periodic Sobolev space](goal) is the real reproducing kernel Hilbert
space on the unit cube generated by the period-one Sobolev kernel, at an order
above half the dimension. -/
abbrev periodicSobolev := @Papers.CateLrNov22.Prior.PeriodicH -- @realizes H^s_{\rm per}(Prior real period-one weighted Fourier RKHS carrier) ; @realizes H(real periodic Sobolev RKHS on the cube)

-- @node: ass:ti-packet-spectrum
/-- In [dimension d](hyp:d), the [translation-invariant packet spectrum
assumption](goal) for [a profile](hyp:Phi), [a density](hyp:mu), [an exponent](hyp:alpha),
[a lower constant](hyp:cm), and [an upper constant](hyp:cp) requires [the
spectral-density relation](step:1) and [an exponent above half the dimension,
a positive lower constant, an upper constant at least as large, and density
bounds by these constants times (1 + squared frequency norm) to the negative exponent](step:2). -/
def Assumptions.tiPacketSpectrum (d : ℕ) (Phi mu : Euclid d → ℝ)
    (alpha cm cp : ℝ) : Prop :=
  tiSpectralDensity d Phi mu ∧
  Prior.assumption_ti_packet_spectrum d mu alpha cm cp

-- @node: ass:ti-packet-domain
/-- In [dimension d](hyp:d), the [packet domain assumption](goal) on
[a domain](hyp:Omega) requires [boundedness](step:1), [Lebesgue measurability up
to a null set](step:2), [nonempty interior](step:3), and [a boundary of zero
Lebesgue measure](step:4). -/
def Assumptions.tiPacketDomain (d : ℕ) (Omega : Set (Euclid d)) : Prop := -- @realizes \Omega(bounded measurable domain with nonempty interior and null boundary)
  Bornology.IsBounded Omega ∧ NullMeasurableSet Omega volume ∧ (interior Omega).Nonempty ∧
  (volume : Measure (Euclid d)) (frontier Omega) = 0

-- @node: ass:ti-packet-design
/-- In [dimension d](hyp:d), the [packet design assumption](goal) for
[a design measure](hyp:PX), [a domain](hyp:Omega), [a density](hyp:pX),
[a lower bound](hyp:cx), and [an upper bound](hyp:Cx) requires [a probability
measure](step:1), [a positive lower bound](step:2), [an upper bound at least as
large](step:3), [a density measurable almost everywhere on the domain](step:4),
[both density bounds at every point of the domain](step:5), and [the measure of
each measurable set to equal the density integral over its intersection with the domain](step:6). -/
def Assumptions.tiPacketDesign (d : ℕ) (PX : Measure (Euclid d)) (Omega : Set (Euclid d)) -- @realizes p_X(probability design represented by its a.e.-measurable density with both stated bounds) ; @realizes c_X(probability design represented by its a.e.-measurable density with both stated bounds) ; @realizes C_X(probability design represented by its a.e.-measurable density with both stated bounds)
    (pX : Euclid d → ℝ) (cx Cx : ℝ) : Prop :=
  IsProbabilityMeasure PX ∧ 0 < cx ∧ cx ≤ Cx ∧ AEMeasurable pX (volume.restrict Omega) ∧
  (∀ x ∈ Omega, cx ≤ pX x ∧ pX x ≤ Cx) ∧
  ∀ A, MeasurableSet A → PX A = ∫⁻ x in A ∩ Omega, ENNReal.ofReal (pX x)

-- @node: ass:sobolev-smoothness
/-- For [dimension d](hyp:d) and [order s](hyp:s), the [Sobolev smoothness
assumption](goal) requires s to exceed half the dimension. -/
def Assumptions.sobolevSmoothness (d : ℕ) (s : ℝ) : Prop := (d : ℝ)/2 < s -- @realizes s(Sobolev smoothness strictly larger than half the dimension)

-- @node: ass:matern-spectrum
/-- In [dimension d](hyp:d), the [Matérn spectral bounds](goal) for
[a density](hyp:mu), [an order s](hyp:s), [a lower constant](hyp:cm), and
[an upper constant](hyp:cp) require [the lower constant to be positive](step:1),
[the upper constant to be at least as large](step:2), and [the density at every
frequency to lie between these constants times (1 + squared frequency norm)
to the power minus s](step:3). -/
def Assumptions.maternSpectrum (d : ℕ) (mu : Euclid d → ℝ) (s cm cp : ℝ) : Prop := -- @realizes c_-(strictly positive lower polynomial spectral-density bound) ; @realizes c_+(finite upper polynomial spectral-density bound at least the lower constant)
  0 < cm ∧ cm ≤ cp ∧ ∀ xi, cm*(1+‖xi‖^2)^(-s) ≤ mu xi ∧ mu xi ≤ cp*(1+‖xi‖^2)^(-s)

-- @node: ass:periodic-sobolev-setting
/-- For [dimension d](hyp:d), [a design measure on the cube](hyp:PX), and
[order s](hyp:s), the [periodic Sobolev setting](goal) requires [positive
dimension](step:1), [s above half the dimension](step:2), and [the uniform
cube design measure](step:3). -/
def Assumptions.periodicSobolevSetting (d : ℕ) (PX : Measure (Cube d)) (s : ℝ) : Prop :=
  1 ≤ d ∧ (d : ℝ)/2 < s ∧ PX = cubeMeasure d

-- @node: ass:sobolev-member-properties
/-- In [dimension d](hyp:d), at [order s](hyp:s), the [Sobolev membership
properties](goal) of [a complex L2 class](hyp:u) require [it to be real almost
everywhere](step:1) and [its angular Fourier magnitude, multiplied by
(1 + squared frequency norm) to the power s/2, to be square integrable](step:2). -/
def Assumptions.sobolevMemberProperties (d : ℕ) (s : ℝ)
    (u : Lp ℂ 2 (volume : Measure (Euclid d))) : Prop :=
  (∀ᵐ x ∂(volume : Measure (Euclid d)), (u x).im = 0) ∧ -- @realizes u(real-valued Lebesgue L2 class, complexified for its Fourier transform)
  MemLp (fun xi => (1+‖xi‖^2)^(s/2) * ‖Prior.angularL2Fourier d u xi‖) 2 volume

-- PRIOR: Papers.CateLrNov22.Prior.matern_rkhs
-- @node: def:restricted-rkhs
/-- In [dimension d](hyp:d), for [a profile with a positive semidefinite difference
kernel](hyp:Phi) and [a domain](hyp:Omega), the [restricted native RKHS
carrier](goal) consists of real functions on the domain admitting a pointwise
extension in the whole-space native RKHS. -/
abbrev restrictedRkhs (d : ℕ) (Phi : Euclid d → ℝ) -- @realizes H_\Omega(Prior restricted native space with its infimum extension norm) ; @realizes H(real native RKHS restricted to the supplied Euclidean domain Omega)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (Omega : Set (Euclid d)) :=
  {f : Omega → ℝ // f ∈ Prior.matern_rkhs d Phi Omega}

/-- In [dimension d](hyp:d), for [a spectral density](hyp:mu), the [weighted
Fourier space](goal) consists of complex functions modulo Lebesgue-almost-everywhere
equality that are square integrable under Lebesgue measure weighted by the
nonnegative extended-real reciprocal of the density. -/
abbrev weightedFourierSpace (d : ℕ) (mu : Euclid d → ℝ) :=
  {g : AEEqFun (Euclid d) ℂ volume //
    MemLp (fun xi => g xi) 2 ((volume : Measure (Euclid d)).withDensity
      (fun xi => ENNReal.ofReal (mu xi)⁻¹))}

-- @node: ass:pin-9
/-- In [dimension d](hyp:d), for [a density](hyp:mu), the [weighted Fourier
equality assumption](goal) says that two members of the weighted Fourier space
are equal exactly when their representing functions agree Lebesgue almost everywhere. -/
def Assumptions.pin9 (d : ℕ) (mu : Euclid d → ℝ) : Prop :=
  ∀ g h : weightedFourierSpace d mu,
    g = h ↔ (g.1 : Euclid d → ℂ) =ᵐ[volume] (h.1 : Euclid d → ℂ)

/-- In [dimension d](hyp:d), for [a density](hyp:mu) and [a member of its weighted
Fourier space](hyp:g), [Fourier symmetry](goal) means that its value at the
negative frequency is the complex conjugate of its value at the original
frequency, Lebesgue almost everywhere. -/
def fourierSymmetry (d : ℕ) (mu : Euclid d → ℝ) (g : weightedFourierSpace d mu) : Prop :=
  ∀ᵐ xi ∂(volume : Measure (Euclid d)), g.1 (-xi) = star (g.1 xi)

/-- In [dimension d](hyp:d), the [real Schwartz space](goal) consists of smooth
real functions whose derivatives decay faster than every inverse polynomial. -/
abbrev schwartzSpace (d : ℕ) := SchwartzMap (Euclid d) ℝ -- @realizes \gS(\R^d)(real Schwartz space of rapidly decreasing smooth functions)

-- keep: Named form of the spectral-density relation of the Fourier conventions, for readers of the statements.
/-- In [dimension d](hyp:d), the [spectral-density relation](goal) for
[a translation profile](hyp:Phi) and [a density](hyp:mu) requires continuity of
the profile, positive semidefiniteness of its difference kernel, strict positivity
and integrability of the density, and the normalized inverse angular Fourier formula. -/
def spectralDensity (d : ℕ) (Phi mu : Euclid d → ℝ) : Prop :=
  (fourierConventions d).2.1 Phi mu

/-- In [dimension d](hyp:d), the [restriction tiling property](goal) for
[a design measure](hyp:PX), [a domain](hyp:Omega), [a class of real functions on
the domain](hyp:F), [a function assigning their norm](hyp:normH), and [an exponent
p](hyp:p) asserts the existence of [a positive maximum scale](step:1), [a positive
count constant](step:2), [a positive squared-norm constant](step:3), [positive L2
lower](step:4) and [upper constants](step:5), [positive L1 lower](step:6) and
[upper constants](step:7), and [a positive essential-supremum constant](step:8),
such that [at every positive scale τ up to the maximum there are at least the
count constant times τ to the power −2p measurable class members of norm at most
one, with disjoint supports, L2 norms bounded by the two L2 constants times τ,
L1 norms bounded by the two L1 constants times τ to the power 1+p, and essential
supremum at most its constant times τ to the power 1−p; every linear combination
has squared norm at most the squared-norm constant times the sum of squared
coefficients](step:9). All L1, L2, and essential-supremum bounds use the design
measure pulled back to the domain. -/
def restrictionTiling (d : ℕ) (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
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
      (∀ j k, j ≠ k → Disjoint (Function.support (h j)) (Function.support (h k))) ∧
      ∀ b : Fin N → ℝ, normH (fun x => ∑ k, b k*h k x)^2 ≤ CH*∑ k, b k^2


-- @node: cubeNativeCurrentSetup
/-- If [the domain and design are the unit cube with its uniform measure and the
profile and density satisfy the Sobolev kernel assumption](hyp:hs), then
[the cube native RKHS is separable, its reproducing kernel is jointly continuous,
and that kernel is nonzero at some pair of cube points](goal). -/
lemma cubeNativeCurrentSetup (d : ℕ) (Phi mu : Euclid d → ℝ)
    [Fact (IsKernelFun (fun x y => Phi (x-y)))] (s cm cp : ℝ)
    (PX : Measure (Euclid d)) (Omega : Set (Euclid d))
    (hs : Assumptions.sobolevCubeSetting d PX Omega Phi mu s cm cp) :
    Assumptions.rkhsSetup (Prior.CubeNativeH d Phi) := by
  have hk := hs.2.2.1
  have hsetup := Prior.cubeNative_setup d Phi hk.1
  have hpos : 0 < ∫ xi, mu xi := by
    apply (integral_pos_iff_support_of_nonneg (fun xi => (hk.2.2.1 xi).le)
      hk.2.2.2.1).mpr
    have hsupp : Function.support mu = Set.univ := by
      ext xi
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (hk.2.2.1 xi)
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr (by exact NeZero.ne volume)
  have hzero := hk.2.2.2.2 0
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul] at hzero
  rw [integral_complex_ofReal] at hzero
  have hPhi : Phi 0 = (2*Real.pi)^(-(d : ℤ)) * ∫ xi, mu xi := by
    exact_mod_cast hzero
  have hPhiPos : 0 < Phi 0 := by
    rw [hPhi]
    exact mul_pos (zpow_pos (by positivity) _) hpos
  let x : Cube d := fun _ => 0
  refine ⟨hsetup.1, hsetup.2.1, x, x, ?_⟩
  let : Fact (IsKernelFun (fun x y : Cube d =>
      Phi (Prior.cubeEuclid d x-Prior.cubeEuclid d y))) :=
    ⟨Prior.cubeNative_positive d Phi⟩
  rw [scalarKernel_ofScalarKernel, sub_self]
  exact ne_of_gt hPhiPos

-- @node: periodicCurrentSetup
/-- If [the Sobolev order exceeds half the dimension](hyp:hs), then [the periodic
Sobolev RKHS is separable, its reproducing kernel is jointly continuous, and that
kernel is nonzero at some pair of cube points](goal). -/
lemma periodicCurrentSetup (d : ℕ) (s : ℝ) (hs : (d : ℝ)/2 < s) :
    Assumptions.rkhsSetup (Prior.PeriodicH d s hs) := by
  have hk := Prior.periodicKappa_setup d s hs
  let x : Cube d := fun _ => 0
  refine ⟨hk.1, hk.2.1, x, x, ?_⟩
  let : Fact (IsKernelFun (Prior.periodicKernel d s)) :=
    ⟨Prior.periodicKernel_positive d s hs⟩
  have hsum := (Prior.periodic_weight_summable d s hs).le_tsum
    (0 : Fin d → ℤ) (fun j _ => Real.rpow_nonneg (by positivity) _)
  have hone : (1 : ℝ) ≤ ∑' k : Fin d → ℤ,
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(-s) := by
    simpa using hsum
  rw [scalarKernel_ofScalarKernel]
  have hdiag : Prior.periodicKernel d s x x =
      ∑' k : Fin d → ℤ, (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(-s) := by
    simp only [Prior.periodicKernel, sub_self, mul_zero, Finset.sum_const_zero,
      Real.cos_zero, mul_one]
  rw [hdiag]
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one hone)

/-- The [continuous Sobolev restriction space](goal) consists of pointwise
restrictions to the domain of continuous representatives of whole-space Sobolev
elements, at nonnegative orders above half the dimension. -/
abbrev sobolevRestriction := @Papers.CateLrNov22.Prior.sobolevRestriction -- @realizes H^s(\Omega)(actual restrictions of the same whole-space Sobolev functions)

/-- The [continuous Sobolev representative](goal) is the unique continuous real
function equal almost everywhere to a whole-space Sobolev element, at a
nonnegative order above half the dimension. -/
abbrev sobolevContinuous := @Papers.CateLrNov22.Prior.sobolevContinuous

/-- The [angular Fourier transform](goal) integrates a real function against
the complex exponential with phase minus the inner product of position and
frequency, without a normalization prefactor. -/
abbrev schwartzFourier := @Papers.CateLrNov22.Prior.angularFourier

/-- The [whole-space native RKHS](goal) is the real reproducing kernel Hilbert
space generated by the positive semidefinite difference kernel of the translation profile. -/
abbrev wholeNative := @Papers.CateLrNov22.Prior.WholeNative -- @realizes H(K)(actual whole-space translation-invariant native RKHS) ; @realizes H(real RKHS of the supplied kernel on the whole Euclidean space)

end
end Papers.CateLrNov22
