module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions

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

-- PRIOR: Papers.CateLrNov22.Prior.rkhs_ball
-- @node: def:rkhs-ball
/-- For [a normed function space](hyp:H) and [a radius](hyp:R), an [RKHS ball
member](goal) is an element of that space whose norm is at most the radius. -/
abbrev rkhsBall := @Papers.CateLrNov22.Prior.rkhs_ball -- @realizes H_R(Prior Hilbert-norm ball carrier with radius R)

-- PRIOR: Papers.CateLrNov22.Prior.capacityAt
-- @node: ass:capacity-cond
/-- For [an eigenvalue sequence](hyp:lambda), [an exponent](hyp:p), and [an upper
constant](hyp:CLambda), the [capacity condition](goal) requires the exponent to lie
strictly between zero and one, the constant to be positive, and every eigenvalue
to be at most that constant times its index plus one raised to minus the reciprocal exponent. -/
def Assumptions.capacityCond := @Papers.CateLrNov22.Prior.capacityAt -- @realizes p(one exponent in the open unit interval and its uniform polynomial spectral upper constant) ; @realizes C_\lambda(one exponent in the open unit interval and its uniform polynomial spectral upper constant)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_capacity_two_sided
-- @node: ass:capacity-two-sided
/-- For [an eigenvalue sequence](hyp:lambda), [an exponent](hyp:p), and [lower and
upper constants](hyp:cLambda,CLambda), the [two-sided capacity condition](goal)
requires an exponent strictly between zero and one and a positive lower constant
no greater than the upper constant; every eigenvalue lies between these constants
times its index plus one raised to minus the reciprocal exponent. -/
def Assumptions.capacityTwoSided := @Papers.CateLrNov22.Prior.assumption_capacity_two_sided -- @realizes c_\lambda(positive lower spectral comparison constant with the same exponent)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_l_infty
-- @node: ass:l-infty
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H),
[an exponent](hyp:p), and [an interpolation constant](hyp:CInfinity), the [uniform
interpolation condition](goal) requires a positive constant bounding every RKHS
function's essential supremum by that constant times its Hilbert norm to the
exponent times its population L2 norm to one minus the exponent. -/
def Assumptions.lInfty := @Papers.CateLrNov22.Prior.assumption_l_infty -- @realizes C_\infty(uniform all-function L-infinity versus Hilbert and L2 interpolation constant)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_bounded_eigen_interp_eigenfunctions
-- @node: ass:bounded-eigenfunctions
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H),
[eigenvalue and eigenfunction sequences](hyp:data), and [a bound](hyp:Bphi), the
[bounded eigenfunction condition](goal) requires the bound to be nonnegative,
to equal the supremum of the essential suprema of the positive-eigenvalue modes,
and to bound each such mode's essential supremum. -/
def Assumptions.boundedEigenfunctions := @Papers.CateLrNov22.Prior.assumption_bounded_eigen_interp_eigenfunctions -- @realizes B_\phi(uniform population essential-supremum bound of the Mercer eigenfunctions)

-- @env: S2
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] -- @realizes H(complete real RKHS carrier on the covariate cube)
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

-- @node: ass:rkhs-setup
/-- For [an RKHS on the covariate cube](hyp:H), the [RKHS setup condition](goal)
requires [separability](step:1), [continuity of the reproducing kernel jointly in
its two arguments](step:2), and [a pair of points where the kernel is nonzero](step:3). -/
def Assumptions.rkhsSetup {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] : Prop :=
  Nonempty (TopologicalSpace.SeparableSpace H) ∧
  Continuous (fun xy : Cube d × Cube d => scalarKernel H xy.1 xy.2) ∧ -- @realizes K(continuous actual scalar reproducing kernel)
  ∃ x y : Cube d, scalarKernel H x y ≠ 0

/-- For [an RKHS on the covariate cube](hyp:H), the [diagonal kernel bound](goal)
is the supremum of the square roots of its diagonal reproducing-kernel values. -/
def kernelBound {d : ℕ} (H : Type*) [NormedAddCommGroup H] -- @realizes \kappa(supremum of square roots of the diagonal of the actual reproducing kernel)
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] : ℝ :=
  sSup (Set.range (fun x : Cube d => Real.sqrt (scalarKernel H x x)))

-- @node: priorKernelSetup
/-- For [an RKHS on the covariate cube](hyp:H), if [the space is separable and
its reproducing kernel is continuous and nonzero somewhere](hyp:hk), then [the
space is separable, its kernel is continuous, and the supremum of its square-root
diagonal kernel values is nonnegative and bounds every such value](goal). -/
lemma priorKernelSetup {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) : Prior.assumption_rkhs_setup H (kernelBound H) := by
  have hcont : Continuous (fun x : Cube d => Real.sqrt (scalarKernel H x x)) := by
    exact Real.continuous_sqrt.comp (hk.2.1.comp (continuous_id.prodMk continuous_id))
  have hb : BddAbove (Set.range (fun x : Cube d => Real.sqrt (scalarKernel H x x))) :=
    (isCompact_range hcont).bddAbove
  have hbound (x : Cube d) : Real.sqrt (scalarKernel H x x) ≤ kernelBound H :=
    le_csSup hb (Set.mem_range_self x)
  obtain ⟨x, y, hxy⟩ := hk.2.2
  exact ⟨hk.1, hk.2.1, (Real.sqrt_nonneg _).trans (hbound x), hbound, rfl⟩

-- PRIOR: Papers.CateLrNov22.Prior.chosenMercer
/-- For [an RKHS on the covariate cube](hyp:H) [that is separable and has a
continuous reproducing kernel nonzero somewhere](hyp:hk), the [padded Mercer
system](goal) is a chosen ordered eigensystem for the uniform probability measure
on the cube, with zero modes added when necessary. -/
def paddedMercer {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) :=
  Prior.chosenMercer H (cubeMeasure d) (kernelBound H) (priorKernelSetup H hk)

-- PRIOR: Papers.CateLrNov22.Prior.positive_mercer_system
-- @node: def:rkhs-spectral-notation
/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer eigenvalues and eigenfunctions](hyp:data), and [a ball
radius](hyp:R) [that is positive](hyp:hR), assuming [separability and a continuous
reproducing kernel nonzero somewhere](hyp:hk), the [RKHS spectral notation](goal)
collects the supremum of square-root diagonal kernel values, the closed Hilbert
ball of that radius, and the strictly positive Mercer modes. -/
def rkhsSpectralNotation {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R : ℝ) (hR : 0 < R) (hk : Assumptions.rkhsSetup H) := -- @realizes R(strictly positive RKHS ball radius)
  (kernelBound H, -- @realizes \kappa(supremum of square-root diagonal kernel values)
    Metric.closedBall (0 : H) R, -- @realizes H_R(Hilbert-norm ball with the same carrier as Prior.rkhs_ball)
    Prior.positive_mercer_system PX data) -- @realizes \lambda_j(supplied positive eigenvalues in their certified order) ; @realizes \phi_j(corresponding supplied positive-spectrum eigenfunctions)
-- clause: kappa is the finite supremum of square-root diagonal kernel values — realized by rkhsSpectralNotation and rkhsSpectralNotation_bound
-- clause: H_R is the Hilbert-norm ball of positive radius R — realized by rkhsSpectralNotation
-- clause: the supremum of the infinity norms in H_R is at most kappa R — realized by rkhsSpectralNotation_envelope
-- clause: the positive eigenvalues are ordered and their eigenfunctions are L2(P_X)-orthonormal eigenfunctions of T_K — realized by rkhsSpectralNotation_system
-- clause: every f has its Mercer expansion over those positive modes — realized by rkhsSpectralNotation_expansion
-- clause: the squared L2(P_X) norm is the sum of squared coefficients — realized by rkhsSpectralNotation_l2
-- clause: the squared Hilbert norm is the sum of squared coefficients divided by eigenvalues — realized by rkhsSpectralNotation_norm

/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer eigenvalues and eigenfunctions](hyp:data), [an RKHS
function](hyp:f), and [an index with positive eigenvalue](hyp:j), the [Mercer
coefficient](goal) is the population L2 inner product of that eigenfunction with
the function. -/
def mercerCoefficients {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data}) (f : H)
    (j : {j : ℕ // 0 < data.1.1 j}) : ℝ :=
  inner ℝ (Prior.kernelL2 PX ((Prior.positive_mercer_system PX data).2 j))
    (Prior.kernelL2 PX f) -- @realizes \beta_j(population L2 coefficient of f at each supplied positive Mercer eigenfunction)

-- PRIOR: Papers.CateLrNov22.Prior.assumption_rkhs_setup
-- @node: rkhsSpectralNotation_bound
/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer data](hyp:data), and [a radius](hyp:R) [that is
positive](hyp:hR), if [the space is separable and its kernel is continuous and
nonzero somewhere](hyp:hk), then [the square-root diagonal kernel values are
bounded above, their supremum is strictly positive, and every such value is at
most the bound recorded in the RKHS spectral notation](goal). -/
lemma rkhsSpectralNotation_bound (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R : ℝ) (hR : 0 < R) (hk : Assumptions.rkhsSetup H) :
    BddAbove (Set.range (fun x : Cube d => Real.sqrt (scalarKernel H x x))) ∧
    0 < (rkhsSpectralNotation H PX data R hR hk).1 ∧
    ∀ x, Real.sqrt (scalarKernel H x x) ≤ (rkhsSpectralNotation H PX data R hR hk).1 := by
  have hsetup := priorKernelSetup H hk
  have hb : BddAbove (Set.range (fun x : Cube d => Real.sqrt (scalarKernel H x x))) := by
    refine ⟨kernelBound H, ?_⟩
    rintro z ⟨x, rfl⟩
    exact hsetup.2.2.2.1 x
  have hpos : 0 < kernelBound H := by
    obtain ⟨x, y, hxy⟩ := hk.2.2
    have hx : kernelFun H x ≠ 0 := by
      intro hz
      apply hxy
      rw [scalarKernel_eq_inner, hz, inner_zero_left]
    have hdiag : Real.sqrt (scalarKernel H x x) = ‖kernelFun H x‖ := by
      rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (hdiag ▸ norm_pos_iff.mpr hx).trans_le (hsetup.2.2.2.1 x)
  exact ⟨hb, hpos, hsetup.2.2.2.1⟩

-- PRIOR: Papers.CateLrNov22.Prior.kernelL2_norm_le
-- @node: rkhsSpectralNotation_envelope
/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer data](hyp:data), and [a radius](hyp:R) [that is
positive](hyp:hR), if [the space is separable and its kernel is continuous and
nonzero somewhere](hyp:hk), then [the supremum over the closed Hilbert ball of
the pointwise supremum of each function's absolute value is at most the
diagonal kernel bound times the radius](goal). -/
lemma rkhsSpectralNotation_envelope (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R : ℝ) (hR : 0 < R) (hk : Assumptions.rkhsSetup H) :
    sSup ((fun f : H => sSup (Set.range (fun x : Cube d => |f x|))) ''
      (rkhsSpectralNotation H PX data R hR hk).2.1) ≤
      (rkhsSpectralNotation H PX data R hR hk).1 * R := by
  have hsetup := priorKernelSetup H hk
  have heval (f : H) (x : Cube d) : |f x| ≤ kernelBound H * ‖f‖ := by
    have hnorm : ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) := by
      rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (norm_apply_le f x).trans
      (mul_le_mul_of_nonneg_right (hnorm ▸ hsetup.2.2.2.1 x) (norm_nonneg f))
  apply csSup_le
  · exact Set.image_nonempty.mpr ⟨0, by simpa [rkhsSpectralNotation] using hR.le⟩
  · rintro z ⟨f, hf, rfl⟩
    apply le_trans (csSup_le (Set.range_nonempty _) (fun z hz => ?_))
      (mul_le_mul_of_nonneg_left (show ‖f‖ ≤ R from by
        simpa [rkhsSpectralNotation, Metric.mem_closedBall, dist_zero_right] using hf)
        hsetup.2.2.1)
    obtain ⟨x, rfl⟩ := hz
    exact heval f x

-- PRIOR: Papers.CateLrNov22.Prior.positive_mercer_system_spec, Papers.CateLrNov22.Prior.orderedMercer
-- @node: rkhsSpectralNotation_system
/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer data](hyp:data), and [a radius](hyp:R) [that is
positive](hyp:hR), assuming [separability and a continuous kernel nonzero
somewhere](hyp:hk), [the retained eigenvalues are positive and nonincreasing,
their eigenfunctions are population L2 orthonormal, and each satisfies the kernel
integral eigenfunction equation at every covariate point](goal). -/
lemma rkhsSpectralNotation_system (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R : ℝ) (hR : 0 < R) (hk : Assumptions.rkhsSetup H) :
    (∀ j, 0 < (rkhsSpectralNotation H PX data R hR hk).2.2.1 j) ∧
    Antitone (rkhsSpectralNotation H PX data R hR hk).2.2.1 ∧
    Orthonormal ℝ (fun j => Prior.kernelL2 PX ((rkhsSpectralNotation H PX data R hR hk).2.2.2 j)) ∧
    ∀ j x, Prior.integralKernel (H := H) PX
      (Prior.kernelL2 PX ((rkhsSpectralNotation H PX data R hR hk).2.2.2 j)) x =
        (rkhsSpectralNotation H PX data R hR hk).2.2.1 j *
          (rkhsSpectralNotation H PX data R hR hk).2.2.2 j x := by
  have h := Prior.positive_mercer_system_spec PX data
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro j x
  exact data.2.2.2.2.2.1 j.1 x

-- PRIOR: Papers.CateLrNov22.Prior.positive_mercer_system_spec
-- @node: rkhsSpectralNotation_expansion
/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer data](hyp:data), and [a radius](hyp:R) [that is
positive](hyp:hR), assuming [separability and a continuous kernel nonzero
somewhere](hyp:hk), [an RKHS function](hyp:f) [is the Hilbert-space sum of the
positive Mercer eigenfunctions weighted by its population L2 coefficients](goal). -/
lemma rkhsSpectralNotation_expansion (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R : ℝ) (hR : 0 < R) (hk : Assumptions.rkhsSetup H) (f : H) :
    HasSum (fun j => mercerCoefficients H PX data f j •
      (rkhsSpectralNotation H PX data R hR hk).2.2.2 j) f := by
  exact (Prior.positive_mercer_system_spec PX data).2.2.2.1 f

-- PRIOR: Papers.CateLrNov22.Prior.positive_mercer_system_spec
-- @node: rkhsSpectralNotation_l2
/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer data](hyp:data), and [a radius](hyp:R) [that is
positive](hyp:hR), [an RKHS function](hyp:f) [has squared population L2 norm equal
to the sum of the squares of its coefficients over the positive Mercer modes](goal). -/
lemma rkhsSpectralNotation_l2 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R : ℝ) (hR : 0 < R) (f : H) :
    ‖Prior.kernelL2 PX f‖^2 = ∑' j, (mercerCoefficients H PX data f j)^2 := by
  exact (Prior.positive_mercer_system_spec PX data).2.2.2.2.1 f

-- PRIOR: Papers.CateLrNov22.Prior.positive_mercer_system_spec
-- @node: rkhsSpectralNotation_norm
/-- For [an RKHS on the covariate cube](hyp:H), [a population measure](hyp:PX),
[certified ordered Mercer data](hyp:data), and [a radius](hyp:R) [that is
positive](hyp:hR), assuming [separability and a continuous kernel nonzero
somewhere](hyp:hk), [an RKHS function](hyp:f) [has squared Hilbert norm equal to
the sum over positive Mercer modes of its squared population L2 coefficients
divided by their eigenvalues](goal). -/
lemma rkhsSpectralNotation_norm (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d))
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R : ℝ) (hR : 0 < R) (hk : Assumptions.rkhsSetup H) (f : H) :
    ‖f‖^2 = ∑' j, (mercerCoefficients H PX data f j)^2 /
      (rkhsSpectralNotation H PX data R hR hk).2.2.1 j := by
  exact (Prior.positive_mercer_system_spec PX data).2.2.2.2.2 f

-- @node: ass:measurability-target
/-- For [a radius](hyp:R) and [a target element](hyp:theta) in a normed space,
the [target condition](goal) says that the target's norm is at most the radius. -/
def Assumptions.measurabilityTarget {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (theta : H) : Prop := ‖theta‖ ≤ R

-- PRIOR: Papers.CateLrNov22.Prior.ballRademacherLocalization
-- @node: def:localized-rkhs-class
/-- For [a covariate space](hyp:X), [an RKHS](hyp:H), [a population measure](hyp:PX),
[a Hilbert ball radius](hyp:R), [a center in that ball](hyp:center), and [a
localization radius](hyp:rho) [that is positive](hyp:hrho), the [localized RKHS
class](goal) consists of functions equal to a member of the Hilbert ball minus
the center, with population L2 norm at most the localization radius. -/
abbrev localizedRkhsClass {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] -- @realizes \mathcal V_\rho(actual H_R minus the fixed center localized in population L2)
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (PX : Measure X) (R : ℝ)
    (center : Prior.rkhs_ball H R) (rho : ℝ) (hrho : 0 < rho) :=
  {f : X → ℝ // f ∈ Prior.ballRademacherLocalization PX R center rho hrho}

-- @node: gaussianCurrentSetup
/-- In [a covariate dimension](hyp:d), for [a Gaussian bandwidth](hyp:sigma)
[that is strictly positive](hyp:hs), [the Gaussian RKHS is separable and has a
continuous reproducing kernel that is nonzero at some pair of points](goal). -/
lemma gaussianCurrentSetup (d : ℕ) (sigma : ℝ) (hs : 0 < sigma) :
    Assumptions.rkhsSetup (Prior.GaussianH d sigma) := by
  have hk := Prior.gaussian_setup d sigma hs
  refine ⟨hk.1, hk.2.1, ?_⟩
  refine ⟨(fun _ => 0), (fun _ => 0), ?_⟩
  rw [Prior.gaussian_scalarKernel d sigma hs]
  norm_num [Prior.gaussian_kernel]

end
end Papers.CateLrNov22
