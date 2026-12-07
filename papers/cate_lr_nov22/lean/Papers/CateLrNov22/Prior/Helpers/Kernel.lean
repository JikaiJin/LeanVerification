module
public import Papers.CateLrNov22.Prior.Helpers.Representatives
public import Papers.CateLrNov22.Prior.Helpers.Projection
public import Papers.CateLrNov22.Prior.Helpers.HilbertBallImage
public import StatLean.NonparametricStatistics.RKHS.Mercer.SquareRoot
public import StatLean.NonparametricStatistics.RKHS.Continuity
public import Papers.CateLrNov22.Prior.Helpers.CompactMercerCoordinates
public import Papers.CateLrNov22.Prior.Helpers.PositiveSpectralOrdering

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X) and [a function](hyp:f)
in [an RKHS](hyp:H), the
[population square-integrable representative](goal) is the function's equivalence
class when it is square-integrable, and zero otherwise. -/
def kernelL2 (PX : Measure X) (f : H) : L2 PX :=
  if h : MemLp (fun x => f x) 2 PX then h.toLp _ else 0
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [a moment exponent](hyp:r),
and [a function](hyp:f) in [an RKHS](hyp:H), the [population norm](goal) is the
real-valued population norm at that exponent, with an infinite norm represented by zero. -/
def kernelNorm (PX : Measure X) (r : ℝ≥0∞) (f : H) : ℝ := populationNorm PX r (fun x => f x)
/-- For [a normed space](hyp:H) and [a real radius](hyp:R), an [RKHS ball
member](goal) consists of an element whose norm is at most that radius. -/
structure rkhs_ball (H : Type*) [NormedAddCommGroup H] (R : ℝ) where
  element : Metric.closedBall (0 : H) R
/-- The [localized packet exponent condition](goal) requires [the exponent](hyp:p)
to be [strictly positive](step:1) and [strictly less than one](step:2). -/
def assumption_localized_packet_setting (p : ℝ) : Prop := 0 < p ∧ p < 1
/-- The [tiled packet exponent condition](goal) requires [the exponent](hyp:p)
to be [strictly positive](step:1) and [strictly less than one](step:2). -/
def assumption_tiled_packet_exponent (p : ℝ) : Prop := 0 < p ∧ p < 1
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H),
[an exponent](hyp:p), [a localization
scale](hyp:tau), [lower and upper L2 constants](hyp:c2,C2), [lower and upper L1
constants](hyp:c1,C1), [an essential-supremum constant](hyp:Ci), and [an RKHS
function](hyp:h), the [packet bounds](goal) require [Hilbert norm at most one](step:1),
[almost-everywhere strong measurability](step:2), [L2 norm at least the lower constant
times the scale](step:3), [L2 norm at most the nonnegative part of the upper constant times the scale](step:4),
[L1 norm at least the lower constant times the scale to the power one plus the
exponent](step:5), [L1 norm at most the nonnegative part of the upper constant times that same power](step:6),
and [essential supremum at most the nonnegative part of its constant times the scale to the power one minus
the exponent](step:7). -/
def packetBounds (PX : Measure X) (p tau c2 C2 c1 C1 Ci : ℝ) (h : H) : Prop :=
  ‖h‖ ≤ 1 ∧ AEStronglyMeasurable (fun x => h x) PX ∧
  c2*tau ≤ kernelNorm PX 2 h ∧ normBound PX 2 (fun x => h x) (C2*tau) ∧
  c1*tau^(1+p) ≤ kernelNorm PX 1 h ∧ normBound PX 1 (fun x => h x) (C1*tau^(1+p)) ∧
  normBound PX ⊤ (fun x => h x) (Ci*tau^(1-p))
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H), and [an exponent](hyp:p),
the [localized packet assumption](goal) asserts the existence of [a positive
cutoff](step:1), [a positive L2 lower constant](step:2), [a positive L2 upper
constant](step:3), [a positive L1 lower constant](step:4), [a positive L1 upper
constant](step:5), and [a positive essential-supremum constant](step:6),
such that [at every positive scale up to the cutoff some RKHS function satisfies
the packet bounds with these constants](step:7). -/
def assumption_localized_packet (PX : Measure X) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (p : ℝ) : Prop :=
  ∃ tau0 c2 C2 c1 C1 Ci : ℝ, 0 < tau0 ∧ 0 < c2 ∧ 0 < C2 ∧ 0 < c1 ∧ 0 < C1 ∧ 0 < Ci ∧
    ∀ tau : ℝ, 0 < tau → tau ≤ tau0 → ∃ h : H, packetBounds PX p tau c2 C2 c1 C1 Ci h
/-- Under [a population measure](hyp:PX) on [a covariate space](hyp:X), the [disjoint-support condition](goal)
for [a finite family of functions](hyp:h) in [an RKHS](hyp:H) says that the set where any two
distinct functions are both nonzero has measure zero. -/
def assumption_pin_17 (PX : Measure X) {N : ℕ} (h : Fin N → H) : Prop :=
  ∀ j k, j ≠ k → PX {x | h j x ≠ 0 ∧ h k x ≠ 0} = 0
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H), and [an exponent](hyp:p),
the [tiled packet assumption](goal) asserts the existence of [a positive cutoff](step:1),
[a positive family-size constant](step:2), [a positive Hilbert energy constant](step:3),
[a positive L2 lower constant](step:4), [a positive L2 upper constant](step:5),
[a positive L1 lower constant](step:6), [a positive L1 upper constant](step:7), and
[a positive essential-supremum constant](step:8), such that
[every positive scale up to the cutoff admits a finite family whose size is at
least the family-size constant times the scale to the power minus twice the
exponent, whose supports are disjoint almost everywhere, whose members satisfy
the packet bounds, and whose every linear combination has squared Hilbert norm
bounded by the energy constant times the sum of squared coefficients](step:9). -/
def assumption_tiled_packet (PX : Measure X) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (p : ℝ) : Prop :=
  ∃ tau0 cN CH c2 C2 c1 C1 Ci : ℝ,
    0 < tau0 ∧ 0 < cN ∧ 0 < CH ∧ 0 < c2 ∧ 0 < C2 ∧ 0 < c1 ∧ 0 < C1 ∧ 0 < Ci ∧
    ∀ tau : ℝ, 0 < tau → tau ≤ tau0 → ∃ N : ℕ, ∃ h : Fin N → H,
      cN*tau^(-2*p) ≤ (N : ℝ) ∧ assumption_pin_17 PX h ∧
      (∀ k, packetBounds PX p tau c2 C2 c1 C1 Ci (h k)) ∧
      ∀ b : Fin N → ℝ, ‖∑ k, b k • h k‖^2 ≤ CH * ∑ k, b k^2
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H),
[a square-integrable function](hyp:f), and
[an evaluation point](hyp:x), the [kernel integral operator's value](goal) is the
population integral of the reproducing kernel at that point times the function. -/
def integralKernel (PX : Measure X) (f : L2 PX) (x : X) : ℝ :=
  ∫ y, scalarKernel H x y * f y ∂PX
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H),
and [sequences of eigenvalues and RKHS functions](hyp:data), the [ordered Mercer condition](goal) requires [nonnegative
eigenvalues](step:1), [nonincreasing eigenvalues](step:2), [zero eigenvalues exactly
at zero functions](step:3), [L2 orthonormality of the positive modes](step:4),
[the pointwise kernel integral eigenfunction equation](step:5), [reconstruction
of every RKHS function by its population L2 coefficients](step:6), [the L2 Parseval
identity](step:7), and [the Hilbert norm identity obtained by dividing squared
coefficients by eigenvalues](step:8). -/
def orderedMercer (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H)) : Prop :=
  (∀ j, 0 ≤ data.1 j) ∧ Antitone data.1 ∧
  (∀ j, data.1 j = 0 ↔ data.2 j = 0) ∧
  Orthonormal ℝ (fun j : {j : ℕ // 0 < data.1 j} => kernelL2 PX (data.2 j)) ∧
  (∀ j x, integralKernel (H := H) PX (kernelL2 PX (data.2 j)) x = data.1 j * data.2 j x) ∧
  (∀ f : H, HasSum (fun j =>
    (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f)) • data.2 j) f) ∧
  (∀ f : H, ‖kernelL2 PX f‖^2 = ∑' j,
    (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2) ∧
  (∀ f : H, ‖f‖^2 = ∑' j,
    (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f))^2 / data.1 j)
/-- For [an RKHS on the cube](hyp:H) and [a diagonal kernel bound](hyp:kappa), the
[RKHS setup assumption](goal) requires [separability](step:1), [continuity of the
scalar kernel](step:2), [a nonnegative bound](step:3), [every square-root diagonal
kernel value to be at most that bound](step:4), and [the bound to equal the
supremum of those values](step:5). -/
def assumption_rkhs_setup {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (kappa : ℝ) : Prop :=
  Nonempty (TopologicalSpace.SeparableSpace H) ∧
  Continuous (fun xy : Cube d × Cube d => scalarKernel H xy.1 xy.2) ∧
  0 ≤ kappa ∧ (∀ x, Real.sqrt (scalarKernel H x x) ≤ kappa) ∧
  kappa = sSup (Set.range (fun x : Cube d => Real.sqrt (scalarKernel H x x)))
/-- For [an RKHS on the cube](hyp:H), [a full-support population probability measure](hyp:PX),
and [a diagonal kernel bound](hyp:kappa), if [the RKHS setup assumption holds](hyp:h),
then, for [a Mercer eigensystem](hyp:E), [ordering its eigenvalues and reindexing
its RKHS eigenfunctions, with zero padding, satisfies the ordered Mercer condition](goal). -/
lemma orderedMercer_of_eigensystem {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d)) [IsProbabilityMeasure PX] [PX.IsOpenPosMeasure]
    (kappa : ℝ) (h : assumption_rkhs_setup H kappa)
    (E : MercerEigensystem PX (scalarKernel H) h.2.1) :
    orderedMercer PX
      (PositiveSpectralOrdering.orderedValue E.eigval
        (E.summable_eigval ⟨h.2.1, isKernelFun_scalarKernel H⟩),
       PositiveSpectralOrdering.reindex E.eigval
        (E.summable_eigval ⟨h.2.1, isKernelFun_scalarKernel H⟩)
        (CompactMercerCoordinates.eigenfunction PX h.2.1 E)) := by
  classical
  let hK := h.2.1
  let hκ := h.2.2.1
  let hdiag := h.2.2.2.1
  let J := CompactMercerCoordinates.embedding PX hK kappa hκ hdiag
  have hJ (f : H) : kernelL2 PX f = J f := by
    have hc := continuous_coe_of_continuous_scalarKernel hK f
    have hm : MemLp (fun x => f x) 2 PX :=
      (hc.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) PX).mono_exponent le_top
    rw [kernelL2, dif_pos hm]
    apply Lp.ext
    exact (MemLp.coeFn_toLp hm).trans
      (CompactMercerCoordinates.embedding_ae PX hK kappa hκ hdiag f).symm
  let e := CompactMercerCoordinates.eigenfunction PX hK E
  let w := E.eigval
  have hw : Summable w := E.summable_eigval ⟨hK, isKernelFun_scalarKernel H⟩
  let v := PositiveSpectralOrdering.orderedValue w hw
  let g := PositiveSpectralOrdering.reindex w hw e
  have he (i : E.ι) : kernelL2 PX (e i) = ContinuousMap.toLp 2 PX ℝ (E.eigfun i) := by
    rw [hJ]
    exact CompactMercerCoordinates.embedding_eigenfunction PX hK kappa hκ hdiag E i
  have he0 (i : E.ι) : e i ≠ 0 := by
    intro hi
    have hz : kernelL2 PX (e i) = 0 := by rw [hi, hJ]; exact map_zero J
    have hh := E.orthonormal.norm_eq_one i
    rw [← he, hz, norm_zero] at hh
    exact zero_ne_one hh
  have hc (f : H) (i : E.ι) :
      inner ℝ (kernelL2 PX (e i)) (kernelL2 PX f) =
        CompactMercerCoordinates.coefficient PX hK kappa hκ hdiag E f i := by
    rw [he, hJ]
    rfl
  have hzero : kernelL2 PX (0 : H) = 0 := by rw [hJ]; exact map_zero J
  change orderedMercer PX (v, g)
  refine ⟨PositiveSpectralOrdering.orderedValue_nonneg w hw,
    PositiveSpectralOrdering.orderedValue_antitone w hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs]
    | some i =>
      simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, (E.eigval_pos i).ne', he0 i, w]
  · have havail (j : {j : ℕ // 0 < v j}) :
        ∃ i, PositiveSpectralOrdering.selected w hw j.1 = some i := by
      cases hs : PositiveSpectralOrdering.selected w hw j.1 with
      | none =>
        have hj := j.2
        simp [v, PositiveSpectralOrdering.orderedValue, hs] at hj
      | some i => exact ⟨i, rfl⟩
    choose label hlabel using havail
    have hinj : Function.Injective label := by
      intro a b hab
      apply Subtype.ext
      exact PositiveSpectralOrdering.selected_injective w hw (hlabel a)
        (by rw [hab]; exact hlabel b)
    have hg (j : {j : ℕ // 0 < v j}) : kernelL2 PX (g j.1) =
        ContinuousMap.toLp 2 PX ℝ (E.eigfun (label j)) := by
      change kernelL2 PX (PositiveSpectralOrdering.reindex w hw e j.1) = _
      rw [PositiveSpectralOrdering.reindex, hlabel j]
      exact he _
    simpa only [hg, Function.comp_def] using E.orthonormal.comp label hinj
  · intro j x
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none =>
      simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, hzero, integralKernel]
    | some i =>
      change integralKernel PX (kernelL2 PX (g j)) x = v j * g j x
      rw [show g j = e i from by simp [g, PositiveSpectralOrdering.reindex, hs],
        show v j = E.eigval i from by simp [v, PositiveSpectralOrdering.orderedValue, hs, w], he]
      rw [CompactMercerCoordinates.eigenfunction_apply]
      exact E.eigen_eq i x
  · intro f
    have hh := PositiveSpectralOrdering.hasSum_reindex w hw
      (CompactMercerCoordinates.expansion PX hK kappa hκ hdiag E f)
      (fun i _ => E.eigval_pos i)
    apply hh.congr_fun
    intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [g, PositiveSpectralOrdering.reindex, hs, hzero]
    | some i => simp [g, PositiveSpectralOrdering.reindex, hs, hc] <;> rfl
  · intro f
    have hh := PositiveSpectralOrdering.hasSum_reindex w hw
      (CompactMercerCoordinates.population_energy PX hK kappa hκ hdiag E f)
      (fun i _ => E.eigval_pos i)
    conv_lhs => rw [hJ]
    symm
    apply HasSum.tsum_eq
    apply hh.congr_fun
    intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [g, PositiveSpectralOrdering.reindex, hs, hzero]
    | some i => simp [g, PositiveSpectralOrdering.reindex, hs, hc]
  · intro f
    have hh := PositiveSpectralOrdering.hasSum_reindex w hw
      (CompactMercerCoordinates.energy PX hK kappa hκ hdiag E f)
      (fun i _ => E.eigval_pos i)
    symm
    apply HasSum.tsum_eq
    apply hh.congr_fun
    intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, hzero]
    | some i => simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, hc, w]

/-- For [an RKHS on the cube](hyp:H), [a full-support population probability measure](hyp:PX),
and [a diagonal kernel bound](hyp:kappa), if [the RKHS setup assumption holds](hyp:h), then [there exist sequences of
eigenvalues and RKHS functions satisfying the ordered Mercer condition](goal). -/
lemma orderedMercer_exists {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d)) [IsProbabilityMeasure PX] [PX.IsOpenPosMeasure]
    (kappa : ℝ) (h : assumption_rkhs_setup H kappa) :
    ∃ data : (ℕ → ℝ) × (ℕ → H), orderedMercer PX data := by
  obtain ⟨E⟩ := exists_mercerEigensystem (μ := PX)
    (show IsMercerKernel ℝ (scalarKernel H) from ⟨h.2.1, isKernelFun_scalarKernel H⟩)
  exact ⟨_, orderedMercer_of_eigensystem H PX kappa h E⟩

/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X) and [an RKHS](hyp:H),
given [eigenvalues and RKHS functions certified
to satisfy the ordered Mercer condition](hyp:data), the [Mercer system](goal) is
the underlying pair of sequences. -/
def mercer_system (PX : Measure X)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data}) :
    (ℕ → ℝ) × (ℕ → H) := data.1
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H),
and [certified ordered Mercer data](hyp:data),
the [positive Mercer system](goal) consists of [the eigenvalue sequence restricted
to strictly positive eigenvalues](step:1) and [the corresponding RKHS functions
on the same restricted index set](step:2), preserving order and multiplicity. -/
def positive_mercer_system (PX : Measure X)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data}) :
    ({j : ℕ // 0 < data.1.1 j} → ℝ) × ({j : ℕ // 0 < data.1.1 j} → H) :=
  (fun j => data.1.1 j.1, fun j => data.1.2 j.1)
/-- Under [a population measure](hyp:PX), for [certified ordered Mercer data](hyp:data),
[restriction to the positive modes gives strictly
positive, nonincreasing eigenvalues, L2 orthonormal functions, reconstruction of
every RKHS function from its L2 coefficients, the L2 Parseval identity, and the
Hilbert norm identity with squared coefficients divided by eigenvalues](goal). -/
lemma positive_mercer_system_spec (PX : Measure X)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data}) :
    (∀ j, 0 < (positive_mercer_system PX data).1 j) ∧
    Antitone (positive_mercer_system PX data).1 ∧
    Orthonormal ℝ (fun j => kernelL2 PX ((positive_mercer_system PX data).2 j)) ∧
    (∀ f : H, HasSum (fun j =>
      (inner ℝ (kernelL2 PX ((positive_mercer_system PX data).2 j)) (kernelL2 PX f)) •
        (positive_mercer_system PX data).2 j) f) ∧
    (∀ f : H, ‖kernelL2 PX f‖^2 = ∑' j,
      (inner ℝ (kernelL2 PX ((positive_mercer_system PX data).2 j)) (kernelL2 PX f))^2) ∧
    (∀ f : H, ‖f‖^2 = ∑' j,
      (inner ℝ (kernelL2 PX ((positive_mercer_system PX data).2 j)) (kernelL2 PX f))^2 /
        (positive_mercer_system PX data).1 j) := by
  simp only [positive_mercer_system]
  rcases data.2 with ⟨hnonneg, hanti, hzero, horth, heigen, hexpand, hparseval, henergy⟩
  have hz (j : ℕ) (hj : ¬ 0 < data.1.1 j) : data.1.2 j = 0 :=
    (hzero j).mp (le_antisymm (le_of_not_gt hj) (hnonneg j))
  have hcoeff (j : ℕ) (hj : ¬ 0 < data.1.1 j) (f : H) :
      inner ℝ (kernelL2 PX (data.1.2 j)) (kernelL2 PX f) = 0 := by
    rw [hz j hj]
    have hkzero : kernelL2 PX (0 : H) = 0 := by
      simp [kernelL2, RKHS.coe_zero]
      rfl
    rw [hkzero, inner_zero_left]
  refine ⟨fun j => j.2, fun i j hij => hanti hij, horth, ?_, ?_, ?_⟩
  · intro f
    apply (hasSum_subtype_iff_of_support_subset (s := {j | 0 < data.1.1 j}) ?_).2
      (hexpand f)
    intro j hj
    by_contra hpos
    exact hj (by simp [hz j hpos])
  · intro f
    rw [hparseval f]
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun j =>
      (inner ℝ (kernelL2 PX (data.1.2 j)) (kernelL2 PX f))^2)
    intro j hj
    by_contra hpos
    exact hj (by simp [hcoeff j hpos f])
  · intro f
    rw [henergy f]
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun j =>
      (inner ℝ (kernelL2 PX (data.1.2 j)) (kernelL2 PX f))^2 / data.1.1 j)
    intro j hj
    by_contra hpos
    exact hj (by simp [hcoeff j hpos f])
/-- For [a population measure](hyp:PX), [certified ordered Mercer data](hyp:data),
and [a real-valued function of an eigenvalue](hyp:F), if [that function vanishes at zero](hyp:hzero), then [its sum
over the positive Mercer eigenvalues equals its sum over all the original
eigenvalues, including zero padding](goal). -/
lemma positive_mercer_tsum (PX : Measure X)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data})
    (F : ℝ → ℝ) (hzero : F 0 = 0) :
    (∑' j, F ((positive_mercer_system PX data).1 j)) = ∑' j, F (data.1.1 j) := by
  simp only [positive_mercer_system]
  apply tsum_subtype_eq_of_support_subset (f := fun j => F (data.1.1 j))
  intro j hj
  by_contra hpos
  have hz : data.1.1 j = 0 :=
    le_antisymm (le_of_not_gt hpos) (data.2.1 j)
  exact hj (by simpa only [hz] using hzero)
-- keep: Retain the proved existence-based full-support Mercer adapter alongside supplied-data interfaces.
/-- For [an RKHS on the cube](hyp:H), [a full-support population probability
measure](hyp:PX), [a diagonal kernel bound](hyp:kappa), and [a certificate of the
RKHS setup assumption](hyp:h), the [chosen Mercer data](goal) are a pair of
eigenvalue and RKHS function sequences certified to satisfy the ordered Mercer condition. -/
def chosenMercer {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (PX : Measure (Cube d)) [IsProbabilityMeasure PX] [PX.IsOpenPosMeasure]
    (kappa : ℝ) (h : assumption_rkhs_setup H kappa) :
    {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data} :=
  ⟨Classical.choose (orderedMercer_exists H PX kappa h),
    Classical.choose_spec (orderedMercer_exists H PX kappa h)⟩
-- keep: Retain the public validity certificate for the supplied Mercer system; it exposes the exact predicate realized by the data.
/-- Under [a population measure](hyp:PX), given [certified ordered Mercer data](hyp:data),
[the extracted Mercer system satisfies the ordered Mercer condition](goal). -/
lemma mercer_system_valid (PX : Measure X)
    (data : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer PX data}) :
    orderedMercer PX (mercer_system PX data) := data.2
/-- For [an eigenvalue sequence](hyp:lambda), [a spectral exponent](hyp:p), and
[an upper spectral constant](hyp:CLambda), the [capacity condition](goal) requires
[a strictly positive exponent](step:1), [an exponent less than one](step:2),
[a strictly positive upper constant](step:3), and [the eigenvalue at each index
to be at most that constant times the index plus one to the power minus the
reciprocal exponent](step:4). -/
def capacityAt (lambda : ℕ → ℝ) (p CLambda : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧
  0 < CLambda ∧
  ∀ j : ℕ, lambda j ≤ CLambda * ((j+1 : ℕ) : ℝ)^(-1/p)
/-- The [capacity assumption](goal) for [an eigenvalue sequence](hyp:lambda)
requires some exponent strictly between zero and one and some positive constant
that bound each eigenvalue by the constant times its index plus one to the
power minus the reciprocal exponent. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def assumption_capacity_cond (lambda : ℕ → ℝ) : Prop :=
  ∃ p CLambda : ℝ, capacityAt lambda p CLambda
/-- For [an eigenvalue sequence](hyp:lambda), [an exponent](hyp:p), and [lower and
upper spectral constants](hyp:cLambda,CLambda), the [two-sided capacity condition](goal)
requires [a positive exponent](step:1), [an exponent less than one](step:2),
[a positive lower constant](step:3), [the lower constant to be at most the upper
constant](step:4), and [every eigenvalue to lie between those constants times
its index plus one to the power minus the reciprocal exponent](step:5). -/
def assumption_capacity_two_sided (lambda : ℕ → ℝ) (p cLambda CLambda : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < cLambda ∧ cLambda ≤ CLambda ∧ ∀ j : ℕ,
    cLambda*((j+1 : ℕ) : ℝ)^(-1/p) ≤ lambda j ∧
    lambda j ≤ CLambda*((j+1 : ℕ) : ℝ)^(-1/p)
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H), [an exponent](hyp:p), and
[an interpolation constant](hyp:CInfinity), the [uniform interpolation assumption](goal)
requires [the constant to be positive](step:1) and [every RKHS function's essential
supremum to be bounded by that constant times its Hilbert norm to the exponent
times its population L2 norm to one minus the exponent](step:2). -/
def assumption_l_infty (PX : Measure X) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (p CInfinity : ℝ) : Prop :=
  0 < CInfinity ∧ ∀ f : H,
    normBound PX ⊤ (fun x => f x) (CInfinity * ‖f‖^p * kernelNorm PX 2 f^(1-p))
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H),
[a ball radius](hyp:R), [an interior
margin](hyp:rhoH), and [two reference regression functions](hyp:barG), the
[projection nondegeneracy assumption](goal) requires [a positive margin](step:1),
[a margin no larger than the radius](step:2), and [the existence of an RKHS element
that equals the treated-minus-control reference contrast almost everywhere and
has Hilbert norm at most the radius minus the margin](step:3). -/
def assumption_projection_nondegenerate (PX : Measure X) (R rhoH : ℝ)
    (barG : Bool → X → ℝ) : Prop :=
  0 < rhoH ∧ rhoH ≤ R ∧ ∃ h : H,
    (fun x => h x) =ᵐ[PX] (fun x => barG true x-barG false x) ∧ ‖h‖ ≤ R-rhoH
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [eigenvalues and functions in an RKHS](hyp:data),
[that RKHS](hyp:H), and [an eigenfunction bound](hyp:Bphi), the [bounded eigenfunction
assumption](goal) requires [a nonnegative bound](step:1), [the supremum of the
essential suprema of the positive modes to equal that bound](step:2), and
[each positive mode's essential supremum to be at most the bound](step:3). -/
def assumption_bounded_eigen_interp_eigenfunctions (PX : Measure X)
    (data : (ℕ → ℝ) × (ℕ → H)) (Bphi : ℝ) : Prop :=
  0 ≤ Bphi ∧
  (⨆ j : {j : ℕ // 0 < data.1 j}, eLpNorm (fun x => data.2 j.1 x) ⊤ PX) =
    ENNReal.ofReal Bphi ∧
  ∀ j, 0 < data.1 j → normBound PX ⊤ (fun x => data.2 j x) Bphi
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X) and [eigenvalues and functions](hyp:data)
in [an RKHS](hyp:H), the [reconstruction assumption](goal) says that every RKHS
function is the Hilbert-space sum of those functions weighted by their population
L2 inner products with it. -/
def assumption_pin_20 (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H)) : Prop :=
  ∀ f : H, HasSum (fun j =>
    (inner ℝ (kernelL2 PX (data.2 j)) (kernelL2 PX f)) • data.2 j) f
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [a moment exponent](hyp:r), and [a direction](hyp:h0)
in [an RKHS](hyp:H), the [confidence two-point direction assumption](goal) requires
[the exponent to be at least two](step:1), [the direction to have population L2
norm one](step:2), and [its essential supremum to be finite](step:3). -/
def assumption_confidence_two_point_direction (PX : Measure X) (r : ℝ≥0∞) (h0 : H) : Prop :=
  2 ≤ r ∧ kernelNorm PX 2 h0 = 1 ∧ eLpNorm (fun x => h0 x) ⊤ PX < ⊤
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [eigenvalues and functions](hyp:data) in
[an RKHS](hyp:H), [a moment exponent](hyp:r), [a spectral exponent](hyp:p),
[lower and upper spectral constants](hyp:cLambda,CLambda), and [an interpolation
constant](hyp:CInfinity), the [polynomial Lr minimax assumption](goal) requires
[the upper capacity condition](step:1), [uniform interpolation](step:2), and
[either tiled packets, or a moment exponent of two together with localized
packets and two-sided capacity](step:3). -/
def assumption_lr_minimax_polynomial_case (PX : Measure X) (data : (ℕ → ℝ) × (ℕ → H))
    (r : ℝ≥0∞) (p cLambda CLambda CInfinity : ℝ) : Prop :=
  capacityAt data.1 p CLambda ∧ assumption_l_infty PX H p CInfinity ∧
  (assumption_tiled_packet PX H p ∨ (r = 2 ∧ assumption_localized_packet PX H p ∧
    assumption_capacity_two_sided data.1 p cLambda CLambda))
/-- For [a population measure](hyp:PX) on [a covariate space](hyp:X), [an RKHS](hyp:H), [an eigenvalue sequence](hyp:lambda),
[a moment exponent](hyp:r), [a spectral exponent](hyp:p), and [lower and upper
spectral constants](hyp:cLambda,CLambda), the [polynomial RKHS sampling assumption](goal)
requires either tiled packets with a spectral exponent strictly between zero
and one, or a moment exponent of two and two-sided capacity. -/
def assumption_rkhs_sampling_polynomial_case (PX : Measure X) (lambda : ℕ → ℝ)
    (r : ℝ≥0∞) (p cLambda CLambda : ℝ) : Prop :=
  (assumption_tiled_packet_exponent p ∧ assumption_tiled_packet PX H p) ∨
    (r = 2 ∧ assumption_capacity_two_sided lambda p cLambda CLambda)
/-- For [a diagonal kernel bound](hyp:kappa), if [the RKHS setup assumption
holds](hyp:hk), then [every RKHS function under consideration](hyp:f) [is measurable
and has finite population norm](goal) at [any moment exponent, including infinity](hyp:r),
under the population probability measure on the cube. -/
lemma kernel_measurable_memLp_probability {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Cube d) ℝ] {PX : Measure (Cube d)} [IsProbabilityMeasure PX]
    (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa) (f : H) (r : ℝ≥0∞) :
    Measurable (fun x => f x) ∧ eLpNorm (fun x => f x) r PX < ⊤ := by
  have hcont : Continuous (fun x => f x) :=
    StatLean.NonparametricStatistics.continuous_coe_of_continuous_scalarKernel hk.2.1 f
  constructor
  · fun_prop
  · exact ((hcont.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      PX).mono_exponent le_top).eLpNorm_lt_top

/-- For [an RKHS on the cube](hyp:H) and [a diagonal kernel bound](hyp:kappa), if
[the RKHS setup assumption holds](hyp:hk), then [an RKHS function](hyp:f)
[is measurable and has finite norm under the uniform cube measure](goal) at
[any moment exponent, including infinity](hyp:r). -/
lemma kernel_measurable_memLp {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (f : H) (r : ℝ≥0∞) :
    Measurable (fun x => f x) ∧ eLpNorm (fun x => f x) r (cubeMeasure d) < ⊤ := by
  exact kernel_measurable_memLp_probability (PX := cubeMeasure d) kappa hk f r

/-- For [an RKHS on the cube](hyp:H) and [a diagonal kernel bound](hyp:kappa), if
[the RKHS setup assumption holds](hyp:hk), then [the map taking an RKHS function
to its L2 equivalence class under the uniform cube measure is real-linear](goal). -/
lemma kernelL2_linear {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) :
    IsLinearMap ℝ (kernelL2 (H := H) (cubeMeasure d)) := by
  have hm (f : H) : MemLp (fun x => f x) 2 (cubeMeasure d) := by
    obtain ⟨hmeas, hfinite⟩ := kernel_measurable_memLp H kappa hk f 2
    exact ⟨hmeas.aestronglyMeasurable, hfinite⟩
  constructor
  · intro f g
    simp only [kernelL2, dif_pos (hm (f + g)), dif_pos (hm f), dif_pos (hm g)]
    simpa only [RKHS.coe_add] using (hm f).toLp_add (hm g)
  · intro a f
    simp only [kernelL2, dif_pos (hm (a • f)), dif_pos (hm f)]
    simpa only [RKHS.coe_smul] using (hm f).toLp_const_smul a

/-- For [an RKHS on the cube](hyp:H) and [a diagonal kernel bound](hyp:kappa), if
[the RKHS setup assumption holds](hyp:hk), then [an RKHS function](hyp:f) [has L2
norm under the uniform cube measure at most the diagonal kernel bound times
its Hilbert norm](goal). -/
lemma kernelL2_norm_le {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (f : H) :
    ‖kernelL2 (cubeMeasure d) f‖ ≤ kappa * ‖f‖ := by
  obtain ⟨hmeas, hfinite⟩ := kernel_measurable_memLp H kappa hk f 2
  have hm : MemLp (fun x => f x) 2 (cubeMeasure d) :=
    ⟨hmeas.aestronglyMeasurable, hfinite⟩
  have heval (x : Cube d) : ‖f x‖ ≤ kappa * ‖f‖ := by
    have hnorm : ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) := by
      rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    exact (norm_apply_le f x).trans
      (mul_le_mul_of_nonneg_right (hnorm ▸ hk.2.2.2.1 x) (norm_nonneg f))
  have hb := Lp.norm_le_of_ae_bound (mul_nonneg hk.2.2.1 (norm_nonneg f))
    (show ∀ᵐ x ∂cubeMeasure d, ‖hm.toLp (fun x => f x) x‖ ≤ kappa * ‖f‖ from by
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx]
      exact heval x)
  simpa [kernelL2, dif_pos hm, measureUnivNNReal, measure_univ] using hb

/-- For [an RKHS on the cube](hyp:H), [a diagonal kernel bound](hyp:kappa), and
[a ball radius](hyp:R), if [the RKHS setup assumption holds](hyp:hk) and [the
radius is positive](hyp:hR), then [the image of the closed Hilbert ball in L2
under the uniform cube measure is closed](goal). -/
lemma ballImage_closed {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R) :
    IsClosed (kernelL2 (cubeMeasure d) '' {f : H | ‖f‖ ≤ R}) := by
  let A : H →L[ℝ] L2 (cubeMeasure d) :=
    ((kernelL2_linear H kappa hk).mk' _).mkContinuous kappa
      (kernelL2_norm_le H kappa hk)
  have hclosed := HilbertBallImage.isClosed_image_ball A R
  change IsClosed (kernelL2 (cubeMeasure d) '' Metric.closedBall (0 : H) R) at hclosed
  simpa only [Metric.closedBall, dist_zero_right] using hclosed
/-- For [an RKHS on the cube](hyp:H) and [a ball radius](hyp:R), if [the radius
is positive](hyp:hR), then [the image of the closed Hilbert ball in L2 under
the uniform cube measure is nonempty](goal). -/
lemma ballImage_nonempty {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (R : ℝ) (hR : 0 < R) :
    (kernelL2 (cubeMeasure d) '' {f : H | ‖f‖ ≤ R}).Nonempty := by
  exact ⟨kernelL2 (cubeMeasure d) (0 : H), 0,
    by simpa only [Set.mem_setOf_eq, norm_zero] using hR.le, rfl⟩
/-- For [an RKHS on the cube](hyp:H), [a diagonal kernel bound](hyp:kappa), and
[a ball radius](hyp:R), if [the RKHS setup assumption holds](hyp:hk) and [the
radius is positive](hyp:hR), then [the image of the closed Hilbert ball in L2
under the uniform cube measure is convex](goal). -/
lemma ballImage_convex {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R) :
    Convex ℝ (kernelL2 (cubeMeasure d) '' {f : H | ‖f‖ ≤ R}) := by
  simpa only [Metric.closedBall, dist_zero_right] using
    (convex_closedBall (0 : H) R).is_linear_image (kernelL2_linear H kappa hk)
/-- For [an RKHS on the cube](hyp:H), [a diagonal kernel bound](hyp:kappa),
[a ball radius](hyp:R), [a certificate of the RKHS setup assumption](hyp:hk), and
[a certificate that the radius is positive](hyp:hR), the [ball metric projection](goal)
projects in population L2 under the uniform cube measure onto [the image of the
closed Hilbert ball](step:1), equipped with certificates that this image is
[nonempty](step:2), [closed](step:3), and [convex](step:4). -/
def ballProjection {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R) :
    MetricProjection (cubeMeasure d) :=
  ⟨kernelL2 (cubeMeasure d) '' {f : H | ‖f‖ ≤ R},
    ballImage_nonempty H R hR, ballImage_closed H kappa R hk hR,
    ballImage_convex H kappa R hk hR⟩


end
end Papers.CateLrNov22.Prior
