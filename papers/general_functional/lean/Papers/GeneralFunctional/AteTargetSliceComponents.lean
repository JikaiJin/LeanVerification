module
public import Papers.GeneralFunctional.AteOwnerSliceComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteTargetSliceComponents

/-- For [the object of type `X` `x`](hyp:x), and [the function `h` with type `Bool × Bool → ℝ`](hyp:h), and [the function `k` with type `Bool → ℝ`](hyp:k), [Multiply the sum of the two target-section values by the difference between the treated and control raw binary regressions](goal). -/
noncomputable def binaryTargetSlice {X : Type*} (x : X) (h : Bool × Bool → ℝ) (k : Bool → ℝ) : ℝ :=
  (k false+k true)*(binaryGammaSlice x h true-binaryGammaSlice x h false)

/-- Assume [`q` represents the density of `Q` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hRep); [`(fun z => armContrastMap z (Definitions.selectedGamma binaryGammaSlice p))` is integrable under `(Q : Measure (X × Bool))`](hyp:hInt). Then [The actual binary target-slice expression is integrable in the outer covariate, and its outer integral equals the arm-contrast integral of the selected regression under the target law](goal). -/
lemma binary_target_slice_integral_formula {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hRep : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Q q)
    (hInt : Integrable (fun z => armContrastMap z (Definitions.selectedGamma binaryGammaSlice p)) (Q : Measure (X × Bool))) :
    Integrable (fun x => binaryTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
      (Definitions.ConditionalDensitySlices p q x).2) μX ∧
    (∫ z, armContrastMap z (Definitions.selectedGamma binaryGammaSlice p) ∂(Q : Measure (X × Bool)))=
      ∫ x, binaryTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
        (Definitions.ConditionalDensitySlices p q x).2 ∂μX := by
  have hW := (GeneralUpperBiasComponents.represented_integrable_iff _ Q q _ hRep).mp hInt
  have hFormula (x : X) :
      (∫ d : Bool, armContrastMap (x,d) (Definitions.selectedGamma binaryGammaSlice p)*q (x,d) ∂Measure.count)=
        binaryTargetSlice x (Definitions.ConditionalDensitySlices p q x).1
          (Definitions.ConditionalDensitySlices p q x).2 := by
    simp only [integral_count]
    norm_num [Fintype.univ_bool,armContrastMap,Definitions.selectedGamma,Definitions.ConditionalDensitySlices,binaryTargetSlice]
    ring
  constructor
  · exact hW.integral_prod_left.congr (ae_of_all _ hFormula)
  · rw [GeneralUpperBiasComponents.represented_integral _ Q q _ hRep,integral_prod _ hW]
    exact integral_congr_ae (ae_of_all _ hFormula)

/-- Assume [positivity of `l`](hyp:hl); [the quantified membership requirements `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2)`](hyp:hAdAll); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift). Then [The binary target satisfies the full slice-integral representation with the arm-contrast map](goal).

In notation: `Assumptions.TargetSliceIntegral μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap (fun P => Definitions.selectedGamma binaryGammaSlice (p P)) AteTargetSliceComponents.binaryTargetSlice`. -/
lemma binary_target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (q : ProbabilityMeasure (X × Bool) → X × Bool → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2))
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap
      (fun P => Definitions.selectedGamma binaryGammaSlice (p P)) binaryTargetSlice := by
  intro P Q praw qraw hRaw
  have hLaw := hAdAll (P,Q) hRaw.1
  have hRawG := (AteRieszComponents.binary_candidate_domain μX l u hl model P Q praw qraw hRaw).2
  have hRawI := (AteRieszComponents.binary_candidate_riesz_data μX l u hl model P Q praw qraw hRaw
    (hNoShift (P,Q) hRaw.1)).2.2.2.2 _ hRawG
  obtain ⟨hI,hFormula⟩ := binary_target_slice_integral_formula μX Q praw qraw hRaw.2.2.1 hRawI.1
  refine ⟨hI,?_⟩
  change (∫ z, armContrastMap z (Definitions.selectedGamma binaryGammaSlice (p P)) ∂(Q : Measure (X × Bool)))=_
  rw [← hFormula]
  have heq : praw =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)] p P :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P praw hRaw.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P (p P) hLaw.2.1)
  have hGamma := (AteOwnerSliceComponents.binary_nuisance_congr_ae μX praw (p P) qraw (q Q) heq).1
  have hx := (Measure.ae_ae_of_ae_prod hGamma).mono fun _ h => Measure.ae_count_iff.mp h
  have hz := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hx
  have hAC : (Q : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hRaw.2.2.1.2.2]
    exact withDensity_absolutelyContinuous _ _
  apply integral_congr_ae
  filter_upwards [hAC.ae_le hz] with z hz
  change Definitions.selectedGamma binaryGammaSlice (p P) (z.1,true)-
      Definitions.selectedGamma binaryGammaSlice (p P) (z.1,false)=
    Definitions.selectedGamma binaryGammaSlice praw (z.1,true)-
      Definitions.selectedGamma binaryGammaSlice praw (z.1,false)
  rw [hz true,hz false]

/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hp), and [positivity `0 < l`](hyp:hl). Then [For the binary local no-shift model, every admissible raw presentation gives an integrable binary target slice whose covariate integral equals the actual arm-contrast target with the selected regression](goal).

The conclusion in notation is `have p := binaryPresentation μX Phat phat; have model := noShiftLocalModel (binaryLocalLaws μX phat r l u); Assumptions.TargetSliceIntegral μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap (fun P => Definitions.selectedGamma binaryGammaSlice (p P)) AteTargetSliceComponents.binaryTargetSlice`. -/
lemma concrete_binary_target_slice_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l) :
    let p := binaryPresentation μX Phat phat
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap
      (fun P => Definitions.selectedGamma binaryGammaSlice (p P)) binaryTargetSlice := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u PQ.1 PQ.2 hPQ
  have hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact hPQ.2
  exact binary_target_slice_representation μX l u hl model p q hAdAll hNoShift

end Papers.GeneralFunctional.AteTargetSliceComponents
