module
public import Papers.GeneralFunctional.ParametricPathComponents
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpReferenceComponents

/-- For [a reference measure](hyp:μ), [a probability law and its raw density](hyp:P,p), [the density representation](hyp:hp), and [strict positivity almost everywhere under the reference](hyp:hPositive), [the reference measure is absolutely continuous with respect to the probability law](goal). -/
lemma positive_density_reference_ac {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ)
    (hp : RepresentsDensity μ P p) (hPositive : ∀ᵐ x ∂μ, 0 < p x) :
    μ ≪ (P : Measure X) := by
  rw [← hp.2.2]
  exact withDensity_absolutelyContinuous' hp.1.ennreal_ofReal.aemeasurable
    (hPositive.mono fun x hx => (ENNReal.ofReal_pos.mpr hx).ne')

/-- For [sigma-finite covariate and outcome references](hyp:μZ,μW), [a joint probability law and its density](hyp:P,p), [the product-reference density representation](hyp:hp), and [strict positivity almost everywhere](hyp:hPositive), [the covariate reference is absolutely continuous with respect to the actual training covariate marginal](goal). No probability normalization of the outcome reference is assumed. -/
lemma positive_joint_marginal_reference_ac {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hPositive : ∀ᵐ o ∂μZ.prod μW, 0 < p o) :
    μZ ≪ (trainingMarginal P : Measure Z) := by
  have hJoint := positive_density_reference_ac (μZ.prod μW) P p hp hPositive
  have hW : μW ≠ 0 := by
    intro hz
    have hP : (P : Measure (Z × W)) = 0 := by simpa [hz] using hp.2.2.symm
    have h := congrArg (fun m : Measure (Z × W) => m Set.univ) hP
    simp at h
  have hWUniv : μW Set.univ ≠ 0 := fun hz => hW (Measure.measure_univ_eq_zero.mp hz)
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hNull
  have hPre : (P : Measure (Z × W)) (Prod.fst ⁻¹' s) = 0 := by
    change Measure.map Prod.fst (P : Measure (Z × W)) s = 0 at hNull
    rwa [Measure.map_apply measurable_fst hs] at hNull
  have hRef := hJoint hPre
  have hSet : (Prod.fst ⁻¹' s : Set (Z × W)) = s ×ˢ Set.univ := by ext x; simp
  rw [hSet,Measure.prod_prod] at hRef
  exact (mul_eq_zero.mp hRef).resolve_right hWUniv

/-- For [sigma-finite covariate and outcome references](hyp:μZ,μW), [training and target laws](hyp:P,Q), [their raw densities and common bounds](hyp:p,q,b₀,b₁), and [the standing anchor density-bound certificate](hyp:h), [the covariate reference is finite and absolutely continuous with respect to the actual training covariate marginal](goal). These properties are derived from the supplied density bounds. -/
lemma anchor_reference_data {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (p : Z × W → ℝ) (q : Z → ℝ) (b₀ b₁ : ℝ)
    (h : Assumptions.AnchorDensityBounds (μZ.prod μW) μZ P Q p q b₀ b₁) :
    IsFiniteMeasure μZ ∧ μZ ≪ (trainingMarginal P : Measure Z) := by
  obtain ⟨hP,hQ,hb₀,_hb₁,hp,hq⟩ := h
  refine ⟨ParametricPathComponents.reference_finite_of_positive_density μZ Q q hQ b₀ hb₀
    (hq.mono fun _ hx => hx.1),?_⟩
  exact positive_joint_marginal_reference_ac μZ μW P p hP
    (hp.mono fun _ hx => lt_of_lt_of_le hb₀ hx.1)

/-- For [two measures](hyp:μ,ν), [absolute continuity of the first with respect to the second](hyp:hAC), [a real function](hyp:f), [a nonnegative real bound](hyp:C,hC), and [an essential supremum estimate under the second measure](hyp:hBound), [the function norm is bounded by C almost everywhere under the first measure](goal). The constant is unchanged when transferring the null set. -/
lemma essential_bound_to_reference {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (hAC : μ ≪ ν) (f : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hBound : eLpNorm f ∞ ν ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have hTop : eLpNorm f ∞ ν ≠ ⊤ := (lt_of_le_of_lt hBound ENNReal.ofReal_lt_top).ne
  apply hAC.ae_le
  filter_upwards [enorm_ae_le_eLpNormEssSup f ν] with x hx
  have hr := ENNReal.toReal_mono hTop hx
  have hReal := hr.trans (ENNReal.toReal_le_of_le_ofReal hC hBound)
  simpa using hReal

end Papers.GeneralFunctional.BumpReferenceComponents
