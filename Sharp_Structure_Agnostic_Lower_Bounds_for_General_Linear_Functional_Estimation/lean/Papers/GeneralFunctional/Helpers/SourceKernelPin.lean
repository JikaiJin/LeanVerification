module
public import Papers.GeneralFunctional.FixedKernelSourceComponents
/-! The simultaneous conditional Lipschitz condition for the shared source kernel. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace Papers.GeneralFunctional.SourceKernelPinRepair
/-- For [the training law](hyp:P), [its conditional kernel](hyp:κ), [the observation score](hyp:ρ),
[the true and fitted regressions](hyp:γ,γhat), [a conditional score mean](hyp:mean), and [a
Lipschitz constant](hyp:C), [the conditional mean condition](goal) requires realization by this
same kernel and score on the entire closed interval between the two regressions, a nonnegative
constant, and the simultaneous Lipschitz bound on one training-marginal full-measure set. -/
-- @node: ass:pin-97
def FixedKernelPin11 {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (κ : Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (γ γhat : Z → ℝ)
    (mean : Z → ℝ → ℝ) (C : ℝ) : Prop :=
  ConditionalFamilySourceDraft.SharedKernelUpperLipschitz P κ ρ γ γhat mean C
end Papers.GeneralFunctional.SourceKernelPinRepair
