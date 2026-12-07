module
public import Papers.GeneralFunctional.Helpers.PresentationBridges

/-! Direct anchor equalities for fixed nuisance versions, without raw-frame assumptions. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.DirectAnchorInvariance
variable {X : Type*} [MeasurableSpace X]

/-- For [an anchor measure](hyp:μ), [a baseline function](hyp:base), [a time-indexed function family](hyp:curve), and [an interval radius](hyp:ct), [anchor invariance](goal) requires [the baseline to be square integrable](step:1) and [every family member within the radius to be square integrable and equal to the baseline in the anchor L2 space](step:2). -/
def CurveInvariant (μ : Measure X) (base : X → ℝ) (curve : ℝ → X → ℝ)
    (ct : ℝ) : Prop :=
  MemLp base 2 μ ∧ ∀ t : ℝ, |t| ≤ ct →
    MemLp (curve t) 2 μ ∧ presentationL2 μ (curve t) = presentationL2 μ base

/-- If [the first function is square integrable](hyp:hf), [the second function is square integrable](hyp:hg), and [their anchor L2 classes are equal](hyp:heq), then [the functions agree almost everywhere under the anchor measure](goal). -/
lemma ae_eq_of_presentation_eq (μ : Measure X) (f g : X → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (heq : presentationL2 μ f = presentationL2 μ g) : f =ᵐ[μ] g := by
  have hclasses : hf.toLp f = hg.toLp g := by
    simpa only [presentationL2, dif_pos hf, dif_pos hg] using heq
  exact (hf.toLp_eq_toLp_iff hg).mp hclasses

/-- If [the population measure is absolutely continuous with respect to the anchor](hyp:hAC), [the current function represents the population class](hyp:hAt), [the baseline function represents the baseline anchor class](hyp:hBase), [the current function is square integrable under the anchor](hyp:hf), and [the two functions have equal anchor L2 classes](hyp:heq), then [the population and baseline class representatives agree almost everywhere under the population measure](goal). -/
lemma population_ae_of_anchor_eq (μ ν : Measure X)
    (baseClass : Lp ℝ 2 μ) (classAt : Lp ℝ 2 ν) (f base : X → ℝ)
    (hAC : ν ≪ μ)
    (hAt : Assumptions.IsSelectedL2Version ν classAt f)
    (hBase : Assumptions.IsSelectedL2Version μ baseClass base)
    (hf : MemLp f 2 μ)
    (heq : presentationL2 μ f = presentationL2 μ base) :
    (classAt : X → ℝ) =ᵐ[ν] (baseClass : X → ℝ) := by
  have hfg : f =ᵐ[μ] base := ae_eq_of_presentation_eq μ f base hf hBase.2.choose heq
  exact (selectedVersion_ae_eq classAt f hAt).symm.trans
    ((hfg.trans (selectedVersion_ae_eq baseClass base hBase)).filter_mono hAC.ae_le)

/-- If [the reference measure is absolutely continuous with respect to the anchor](hyp:hAC), [the current and baseline functions represent their respective reference L2 classes](hyp:hAt,hBase), [both functions are square integrable under the anchor](hyp:hf,hb), and [their anchor L2 classes coincide](hyp:heq), then [their reference L2 classes are equal](goal). -/
lemma reference_eq_of_anchor_eq (μ τ : Measure X)
    (classAt baseClass : Lp ℝ 2 μ) (f base : X → ℝ)
    (hAC : μ ≪ τ)
    (hAt : Assumptions.IsSelectedL2Version μ classAt f)
    (hBase : Assumptions.IsSelectedL2Version μ baseClass base)
    (hf : MemLp f 2 τ) (hb : MemLp base 2 τ)
    (heq : presentationL2 τ f = presentationL2 τ base) : classAt = baseClass := by
  apply Lp.ext
  have hfg := (ae_eq_of_presentation_eq τ f base hf hb heq).filter_mono hAC.ae_le
  exact (selectedVersion_ae_eq classAt f hAt).symm.trans
    (hfg.trans (selectedVersion_ae_eq baseClass base hBase))

/-- If [the function family is invariant in anchor L2 throughout the closed interval](hyp:hInv), [the baseline function represents its anchor class](hyp:hBase), [each family member represents its population class throughout the interval](hyp:hAt), and [each population measure is absolutely continuous with respect to the anchor there](hyp:hAC), then [each population class representative agrees almost everywhere with the baseline representative under its population measure throughout that interval](goal). -/
-- keep: Reusable complete-interval raw-to-population invariance bridge retained under
-- its original same-version hypotheses.
lemma curve_to_population_ae (μ : Measure X) (ν : ℝ → Measure X)
    (baseClass : Lp ℝ 2 μ) (classes : (t : ℝ) → Lp ℝ 2 (ν t))
    (base : X → ℝ) (curve : ℝ → X → ℝ) (ct : ℝ)
    (hInv : CurveInvariant μ base curve ct)
    (hBase : Assumptions.IsSelectedL2Version μ baseClass base)
    (hAt : ∀ t : ℝ, |t| ≤ ct →
      Assumptions.IsSelectedL2Version (ν t) (classes t) (curve t))
    (hAC : ∀ t : ℝ, |t| ≤ ct → ν t ≪ μ) :
    ∀ t : ℝ, |t| ≤ ct →
      (classes t : X → ℝ) =ᵐ[ν t] (baseClass : X → ℝ) := by
  intro t ht
  exact population_ae_of_anchor_eq μ (ν t) baseClass (classes t) (curve t) base
    (hAC t ht) (hAt t ht) hBase (hInv.2 t ht).1 (hInv.2 t ht).2

/-- Suppose [the regression family](hyp:hγInv) and [the auxiliary family](hyp:hαInv) are invariant in anchor L2 throughout the closed interval, [the baseline regression function represents its reference class](hyp:hγBase), [the regression family represents the corresponding reference classes](hyp:hγAt), [the baseline auxiliary function represents its anchor class](hyp:hαBase), and [the auxiliary family represents the corresponding population classes](hyp:hαAt). If [the reference measure](hyp:hRef) and [all population measures on the interval](hyp:hPop) are absolutely continuous with respect to the anchor, then [throughout the interval the regression classes equal their baseline and the auxiliary representatives agree almost everywhere with their baseline under the current population measure](goal). -/
lemma pair_to_reference_and_population
    (μ τ : Measure X) (ν : ℝ → Measure X)
    (γbase : Lp ℝ 2 μ) (γclasses : ℝ → Lp ℝ 2 μ)
    (αbase : Lp ℝ 2 τ) (αclasses : (t : ℝ) → Lp ℝ 2 (ν t))
    (γrawBase αrawBase : X → ℝ) (γcurve αcurve : ℝ → X → ℝ) (ct : ℝ)
    (hγInv : CurveInvariant τ γrawBase γcurve ct)
    (hαInv : CurveInvariant τ αrawBase αcurve ct)
    (hγBase : Assumptions.IsSelectedL2Version μ γbase γrawBase)
    (hγAt : ∀ t : ℝ, |t| ≤ ct →
      Assumptions.IsSelectedL2Version μ (γclasses t) (γcurve t))
    (hαBase : Assumptions.IsSelectedL2Version τ αbase αrawBase)
    (hαAt : ∀ t : ℝ, |t| ≤ ct →
      Assumptions.IsSelectedL2Version (ν t) (αclasses t) (αcurve t))
    (hRef : μ ≪ τ) (hPop : ∀ t : ℝ, |t| ≤ ct → ν t ≪ τ) :
    ∀ t : ℝ, |t| ≤ ct → γclasses t = γbase ∧
      (αclasses t : X → ℝ) =ᵐ[ν t] (αbase : X → ℝ) := by
  intro t ht
  constructor
  · exact reference_eq_of_anchor_eq μ τ (γclasses t) γbase (γcurve t) γrawBase
      hRef (hγAt t ht) hγBase (hγInv.2 t ht).1 hγInv.1 (hγInv.2 t ht).2
  · exact population_ae_of_anchor_eq τ (ν t) αbase (αclasses t) (αcurve t) αrawBase
      (hPop t ht) (hαAt t ht) hαBase (hαInv.2 t ht).1 (hαInv.2 t ht).2

end Papers.GeneralFunctional.DirectAnchorInvariance
