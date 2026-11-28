module

public import StatLean.NonparametricStatistics.RKHS.Moore
public import StatLean.NonparametricStatistics.RKHS.Uniqueness
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic

@[expose] public section

open StatLean.NonparametricStatistics RKHS
open scoped InnerProductSpace
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.RealFeatureNative

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (φ : X → E)

/-- For [a feature map φ into a real Hilbert space](hyp:φ), the
[feature span](goal) is the closure of the real linear span of its feature vectors. -/
def featureSpan : Submodule ℝ E := (Submodule.span ℝ (Set.range φ)).topologicalClosure

/-- For [a feature map φ](hyp:φ), [its feature span is a closed subset of
the ambient Hilbert space](goal). -/
instance featureSpan_isClosed : IsClosed ((featureSpan φ : Submodule ℝ E) : Set E) :=
  Submodule.isClosed_topologicalClosure _

/-- For [a feature map φ](hyp:φ), [its feature span is complete in the
inherited norm](goal). -/
instance featureSpan_complete : CompleteSpace (featureSpan φ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- [The feature vector at every input belongs to the feature span](goal). -/
lemma feature_mem (x : X) : φ x ∈ featureSpan φ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)

/-- For [a feature map φ](hyp:φ), [its feature span forms a real reproducing
kernel Hilbert space](goal), with [continuous evaluation given by inner products
with feature vectors](step:1) and [distinct vectors defining distinct functions](step:2). -/
instance featureSpan_rkhs : RKHS ℝ (featureSpan φ) X ℝ where
  coeCLM := (ContinuousLinearMap.pi fun x => innerSL ℝ (φ x)).comp (Submodule.subtypeL _)
  coeCLM_injective := by
    intro f g hfg
    have h0 : ∀ x, ⟪φ x, ((f : E) - (g : E))⟫_ℝ = 0 := by
      intro x
      have hx := congrFun hfg x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
        innerSL_apply_apply] at hx
      rw [inner_sub_right]
      exact sub_eq_zero.mpr hx
    have hmem : ((f : E) - (g : E)) ∈ featureSpan φ := Submodule.sub_mem _ f.2 g.2
    have hsub : featureSpan φ ≤ (ℝ ∙ ((f : E) - (g : E)))ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h0 x)
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub hmem)
    have hfg0 : (f : E) - (g : E) = 0 := inner_self_eq_zero.mp hz
    exact Subtype.ext (sub_eq_zero.mp hfg0)

-- keep: Public mathematical interface retained under the proof-preservation contract.
/-- [The value at x of a function represented in the feature span is the inner
product of the feature vector at x with its representing vector](goal). -/
lemma featureSpan_apply (f : featureSpan φ) (x : X) : f x = ⟪φ x, (f : E)⟫_ℝ := rfl

/-- For [a feature map φ](hyp:φ) and [an input x](hyp:x), the
[kernel section at x](goal) is the vector in the feature span representing
evaluation at x by inner product. -/
def featureKernelFun (x : X) : featureSpan φ :=
  @kernelFun ℝ _ X (featureSpan φ) _ _ (featureSpan_complete φ) (featureSpan_rkhs φ) x

/-- [The kernel section at x, viewed in the ambient Hilbert space, equals
the feature vector at x](goal). -/
lemma featureKernelFun_coe (x : X) : (featureKernelFun φ x : E) = φ x := by
  have key := @inner_kernelFun ℝ _ X (featureSpan φ) _ _
    (featureSpan_complete φ) (featureSpan_rkhs φ) x
  have h : (@kernelFun ℝ _ X (featureSpan φ) _ _ (featureSpan_complete φ)
      (featureSpan_rkhs φ) x) = ⟨φ x, feature_mem φ x⟩ :=
    ext_inner_right ℝ fun v => by rw [key v]; rfl
  exact congrArg Subtype.val h

/-- [The scalar reproducing kernel of the feature span is the inner product
of the feature vectors at its two inputs](goal). -/
lemma featureSpan_scalarKernel : scalarKernel (featureSpan φ) = (fun x y => ⟪φ x, φ y⟫_ℝ) := by
  funext x y
  change ⟪φ x, (featureKernelFun φ y : E)⟫_ℝ = _
  rw [featureKernelFun_coe]

/-- For [a feature map φ](hyp:φ) and [a coefficient vector a in the ambient
Hilbert space](hyp:a), the [projected coefficient vector](goal) is the
orthogonal projection of a onto the feature span. -/
def projectCoefficients (a : E) : featureSpan φ :=
  ⟨(featureSpan φ).starProjection a, Submodule.starProjection_apply_mem _ a⟩

/-- [The function represented by the projected coefficient vector has value
at x equal to the inner product of the feature vector at x with the original
coefficient vector](goal). -/
lemma projectCoefficients_apply (a : E) (x : X) :
    projectCoefficients φ a x = ⟪φ x, a⟫_ℝ := by
  have hz : ⟪φ x, a - (featureSpan φ).starProjection a⟫_ℝ = 0 :=
    Submodule.sub_starProjection_mem_orthogonal (K := featureSpan φ) a _ (feature_mem φ x)
  change ⟪φ x, (featureSpan φ).starProjection a⟫_ℝ = _
  rw [inner_sub_right] at hz
  exact (sub_eq_zero.mp hz).symm

/-- [Projecting a coefficient vector onto the feature span cannot increase
its norm](goal). -/
lemma projectCoefficients_norm_le (a : E) : ‖projectCoefficients φ a‖ ≤ ‖a‖ :=
  (featureSpan φ).norm_starProjection_apply_le a

variable (K : X → X → ℝ) [Fact (IsKernelFun K)]
variable (hK : ∀ x y, ⟪φ x, φ y⟫_ℝ = K x y)

include hK in
/-- If the inner products of feature vectors equal K at every pair of inputs,
then [there exists a real linear isometric equivalence from the canonical
Hilbert space of K to the feature span that preserves every function value](goal). -/
lemma exists_featureIsometry :
    ∃ e : OfScalarKernel ℝ K ≃ₗᵢ[ℝ] featureSpan φ,
      ∀ (f : OfScalarKernel ℝ K) (x : X), (e f) x = f x := by
  apply exists_isometryEquiv_of_scalarKernel_eq
  rw [scalarKernel_ofScalarKernel, featureSpan_scalarKernel]
  funext x y
  exact (hK x y).symm

/-- For [a feature map φ](hyp:φ) and [a positive semidefinite kernel K](hyp:K)
such that [feature inner products equal K at every pair of inputs](hyp:hK), the
[feature isometry](goal) is a chosen real linear isometric equivalence from
the canonical Hilbert space of K to the feature span that preserves function values. -/
def featureIsometry : OfScalarKernel ℝ K ≃ₗᵢ[ℝ] featureSpan φ :=
  Classical.choose (exists_featureIsometry φ K hK)

/-- If feature inner products equal K at every pair of inputs, then
[the feature isometry preserves the value of every function at every input](goal). -/
lemma featureIsometry_apply (f : OfScalarKernel ℝ K) (x : X) :
    (featureIsometry φ K hK f) x = f x :=
  Classical.choose_spec (exists_featureIsometry φ K hK) f x

/-- For [a feature map φ](hyp:φ), [a positive semidefinite kernel K](hyp:K),
[an equality between feature inner products and K at every pair of inputs](hyp:hK),
and [a function f in the canonical Hilbert space of K](hyp:f), the
[coefficient vector of f](goal) is its image under the feature isometry,
viewed in the ambient Hilbert space. -/
def coeff (f : OfScalarKernel ℝ K) : E := (featureIsometry φ K hK f : featureSpan φ)

/-- If feature inner products equal K at every pair of inputs, then
[the norm of the coefficient vector of f equals the Hilbert space norm of f](goal). -/
lemma coeff_norm (f : OfScalarKernel ℝ K) : ‖coeff φ K hK f‖ = ‖f‖ :=
  (featureIsometry φ K hK).norm_map f

/-- If feature inner products equal K at every pair of inputs, then
[the inner product of the feature vector at x with the coefficient vector of f
equals the value of f at x](goal). -/
lemma coeff_apply (f : OfScalarKernel ℝ K) (x : X) : ⟪φ x, coeff φ K hK f⟫_ℝ = f x :=
  featureIsometry_apply φ K hK f x

/-- For [a feature map φ](hyp:φ), [a positive semidefinite kernel K](hyp:K),
[an equality between feature inner products and K at every pair of inputs](hyp:hK),
and [an ambient coefficient vector a](hyp:a), the [realized function](goal)
is the inverse image under the feature isometry of the projection of a onto
the feature span. -/
def realize (a : E) : OfScalarKernel ℝ K :=
  (featureIsometry φ K hK).symm (projectCoefficients φ a)

/-- If feature inner products equal K at every pair of inputs, then
[the function realized by a coefficient vector a has value at x equal to
the inner product of the feature vector at x with a](goal). -/
lemma realize_apply (a : E) (x : X) : realize φ K hK a x = ⟪φ x, a⟫_ℝ := by
  have he := featureIsometry_apply φ K hK (realize φ K hK a) x
  simp only [realize, LinearIsometryEquiv.apply_symm_apply] at he
  unfold realize
  rw [← he, projectCoefficients_apply]

/-- If feature inner products equal K at every pair of inputs, then
[the Hilbert space norm of the function realized by a coefficient vector
is at most the norm of that vector](goal). -/
lemma realize_norm_le (a : E) : ‖realize φ K hK a‖ ≤ ‖a‖ := by
  calc
    ‖realize φ K hK a‖ = ‖projectCoefficients φ a‖ := (featureIsometry φ K hK).symm.norm_map _
    _ ≤ ‖a‖ := projectCoefficients_norm_le φ a

end Papers.CateLrNov22.Prior.NativeFourier.RealFeatureNative
