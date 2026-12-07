import Papers.GeneralFunctional.Helpers.ExampleReadings
import Papers.GeneralFunctional.Helpers.ConcreteModels
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AnchorDerivativeSlackDraft
variable {X : Type*} [MeasurableSpace X]

/-- [The WAD anchor-data type packages one probability law, its actual represented density and its derivative budget](goal). The density must satisfy the existing continuous-in-treatment derivative condition; arbitrary unrelated functions cannot supply this package. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX). -/
def WadAnchorData (μX : Measure X) :=
  {a : ProbabilityMeasure ((X × ℝ) × Bool) × (((X × ℝ) × Bool → ℝ) × ℝ) //
    RepresentsDensity (continuousReference μX) a.1 a.2.1 ∧
      Assumptions.WadAnchorDensityDerivative a.2.1 a.2.2}

/-- [The EQD anchor-data type packages one probability law, its actual represented density, source differentiability and the three derivative budgets](goal). These are the density and budgets used in the subsequent slack condition. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX). -/
def EqdAnchorData (μX : Measure X) :=
  {a : ProbabilityMeasure ((X × ℝ) × ℝ) × (((X × ℝ) × ℝ → ℝ) × (ℝ × ℝ × ℝ)) //
    RepresentsDensity ((μX.prod intervalReference).prod intervalReference) a.1 a.2.1 ∧
      Assumptions.EqdDensityDifferentiability a.2.1 ∧
      Assumptions.EqdDensityDerivativeBudgets μX a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2}

/-- [The source derivative-slack condition uses the derivatives of the packaged anchor density](goal). For WAD it compares the pointwise supremum on X × [0,1] × Bool with its treatment-derivative budget. For EQD it compares the three essential suprema under the full product reference with the corresponding treatment, outcome and second-outcome budgets. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the actual anchor-data package](hyp:data). -/
-- @node: ass:examples-derivative-slack
def SourceExamplesDerivativeSlack (μX : Measure X)
    (data : WadAnchorData μX ⊕ EqdAnchorData μX) : Prop :=
  match data with
  | Sum.inl a =>
    (⨆ x : X, ⨆ d : Set.Icc (0 : ℝ) 1, ⨆ y : Bool, ENNReal.ofReal
      |derivWithin (fun t => a.val.2.1 ((x,t),y)) (Set.Icc 0 1) d.val|) <
      ENNReal.ofReal a.val.2.2
  | Sum.inr a =>
    eLpNorm (fun o => derivWithin (fun t => a.val.2.1 ((o.1.1,t),o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal a.val.2.2.1 ∧
    eLpNorm (fun o => derivWithin (fun y => a.val.2.1 (o.1,y)) (Set.Icc 0 1) o.2)
      ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal a.val.2.2.2.1 ∧
    eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => a.val.2.1 (o.1,v))
      (Set.Icc 0 1) y) (Set.Icc 0 1) o.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal a.val.2.2.2.2

/-- [The source Pin43 condition is the same anchor-specific derivative-slack condition](goal). It uses the packaged WAD or EQD anchor data and preserves the corresponding domain and norm choice. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the actual anchor-data package](hyp:data). -/
-- @node: ass:pin-43
def SourcePin43 (μX : Measure X) (data : WadAnchorData μX ⊕ EqdAnchorData μX) : Prop :=
  SourceExamplesDerivativeSlack μX data

/-- [The WAD anchor-data package retains the anchor probability law, its represented density and its positive treatment-derivative budget with the source derivative bound](goal). The density and budget are retained literally. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the anchor training law](hyp:P), [the density presentation](hyp:p), [the treatment-derivative budget](hyp:Cd), [the density representation](hyp:hp), [the actual anchor derivative condition](hyp:hd). -/
def wad_data (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (p : (X × ℝ) × Bool → ℝ) (Cd : ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hd : Assumptions.WadAnchorDensityDerivative p Cd) : WadAnchorData μX :=
  ⟨⟨P,p,Cd⟩,hp,hd⟩

/-- [The EQD anchor-data package retains the anchor probability law, its represented density, source differentiability and its three positive derivative budgets](goal). The same density and three budgets are retained. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the anchor training law](hyp:P), [the density presentation](hyp:p), [the treatment-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the density representation](hyp:hp), [the actual density differentiability condition](hyp:hc), [the actual anchor derivative condition](hyp:hd). -/
def eqd_data (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p : (X × ℝ) × ℝ → ℝ) (CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂) : EqdAnchorData μX :=
  ⟨⟨P,p,CX,CY₁,CY₂⟩,hp,hc,hd⟩

/-- [Slack for the constructed WAD anchor package is equivalent to the stated strict pointwise treatment-derivative bound](goal). The supremum ranges over every covariate, treatment in [0,1] and binary outcome. Use [the covariate reference](hyp:μX), [the anchor training law](hyp:P), [the density presentation](hyp:p), [the treatment-derivative budget](hyp:Cd), [the density representation](hyp:hp), [the actual anchor derivative condition](hyp:hd). -/
lemma wad_slack_iff (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (p : (X × ℝ) × Bool → ℝ) (Cd : ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (hd : Assumptions.WadAnchorDensityDerivative p Cd) :
    SourceExamplesDerivativeSlack μX (Sum.inl (wad_data μX P p Cd hp hd)) ↔
      (⨆ x : X, ⨆ d : Set.Icc (0 : ℝ) 1, ⨆ y : Bool, ENNReal.ofReal
        |derivWithin (fun t => p ((x,t),y)) (Set.Icc 0 1) d.val|) < ENNReal.ofReal Cd := Iff.rfl

/-- [Slack for the constructed EQD anchor package is equivalent to all three displayed strict essential derivative bounds](goal). All three norms use the same full product reference and the actual represented anchor density. Use [the covariate reference](hyp:μX), [the anchor training law](hyp:P), [the density presentation](hyp:p), [the treatment-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the density representation](hyp:hp), [the actual density differentiability condition](hyp:hc), [the actual anchor derivative condition](hyp:hd). -/
lemma eqd_slack_iff (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p : (X × ℝ) × ℝ → ℝ) (CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂) :
    SourceExamplesDerivativeSlack μX (Sum.inr (eqd_data μX P p CX CY₁ CY₂ hp hc hd)) ↔
      eLpNorm (fun o => derivWithin (fun t => p ((o.1.1,t),o.2)) (Set.Icc 0 1) o.1.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => p (o.1,y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => p (o.1,v)) (Set.Icc 0 1) y)
        (Set.Icc 0 1) o.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
          ENNReal.ofReal CY₂ := Iff.rfl

/-- [Source Pin43 and source derivative slack are equivalent for the same anchor package](goal). This is a definitional identification. Use [the covariate reference](hyp:μX), [the actual anchor-data package](hyp:data). -/
lemma source_pin43_iff (μX : Measure X) (data : WadAnchorData μX ⊕ EqdAnchorData μX) :
    SourcePin43 μX data ↔ SourceExamplesDerivativeSlack μX data := Iff.rfl

/-- [The derivative budget stored in WAD anchor data is positive](goal). Positivity comes from the packaged source derivative assumption. Use [the covariate reference](hyp:μX), [the actual anchor-data package](hyp:data). -/
lemma wad_positive_budget (μX : Measure X) (data : WadAnchorData μX) :
    0 < data.val.2.2 := data.property.2.1

/-- [All three derivative budgets stored in EQD anchor data are positive](goal). Positivity comes from the packaged source budget assumption. Use [the covariate reference](hyp:μX), [the actual anchor-data package](hyp:data). -/
lemma eqd_positive_budgets (μX : Measure X) (data : EqdAnchorData μX) :
    0 < data.val.2.2.1 ∧ 0 < data.val.2.2.2.1 ∧ 0 < data.val.2.2.2.2 :=
  ⟨data.property.2.2.1,data.property.2.2.2.1,data.property.2.2.2.2.1⟩


/-- [Dividing an extended nonnegative norm by a positive finite real budget gives a value below one exactly when the norm is below that budget](goal). Use [the extended nonnegative norm](hyp:n), [the real budget](hyp:C), [its strict positivity](hyp:hC). -/
lemma norm_ratio_lt_one (n : ℝ≥0∞) (C : ℝ) (hC : 0 < C) :
    n / ENNReal.ofReal C < 1 ↔ n < ENNReal.ofReal C := by
  rw [ENNReal.div_lt_iff (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hC)))
    (Or.inl ENNReal.ofReal_ne_top),one_mul]

/-- [EQD source slack is equivalent to the maximum of its three derivative-to-budget ratios being below one](goal). The ratios retain the actual anchor derivatives, product reference and positive packaged budgets. Use [the covariate reference](hyp:μX), [the actual anchor-data package](hyp:data). -/
lemma eqd_max_ratio_slack_iff (μX : Measure X) (data : EqdAnchorData μX) :
    SourceExamplesDerivativeSlack μX (Sum.inr data) ↔
      max
        (eLpNorm (fun o => derivWithin (fun t => data.val.2.1 ((o.1.1,t),o.2))
          (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) /
            ENNReal.ofReal data.val.2.2.1)
        (max
          (eLpNorm (fun o => derivWithin (fun y => data.val.2.1 (o.1,y))
            (Set.Icc 0 1) o.2) ⊤ ((μX.prod intervalReference).prod intervalReference) /
              ENNReal.ofReal data.val.2.2.2.1)
          (eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => data.val.2.1 (o.1,v))
            (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
            ⊤ ((μX.prod intervalReference).prod intervalReference) / ENNReal.ofReal data.val.2.2.2.2)) < 1 := by
  simp only [max_lt_iff,norm_ratio_lt_one _ _ (eqd_positive_budgets μX data).1,
    norm_ratio_lt_one _ _ (eqd_positive_budgets μX data).2.1,
    norm_ratio_lt_one _ _ (eqd_positive_budgets μX data).2.2]
  rfl

end Papers.GeneralFunctional.AnchorDerivativeSlackDraft

#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.WadAnchorData
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.EqdAnchorData
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.SourceExamplesDerivativeSlack
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.SourcePin43
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.wad_data
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.eqd_data
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.wad_slack_iff
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.eqd_slack_iff
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.source_pin43_iff
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.wad_positive_budget
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.eqd_positive_budgets
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.norm_ratio_lt_one
#print axioms Papers.GeneralFunctional.AnchorDerivativeSlackDraft.eqd_max_ratio_slack_iff
