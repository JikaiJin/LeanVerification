module

public import Papers.GeneralFunctional.AttThetaComponents

/-!
# ATT with the actual treated-covariate coupling
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

-- @env: S9
variable {X : Type*} [MeasurableSpace X]


/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc), and [the identity `Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c`](hyp:hoverlap), and [the identity `Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1, (o.1.2, o.2))) (applicationDensity μX (fun _ => True) (attTargetLaw Phat)) l u`](hyp:hb), and [a probability covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.AttSlicingNondegeneracy μX`)](hyp:hnondeg), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hfloor). Then [There is a positive local model radius for which the lifted ATT model satisfies the application framework, and the original coupled candidate class satisfies the concrete nonquadratic minimax lower-rate property both for the control-mean component and for ATT itself, using the same regression and auxiliary nuisances](goal).

The conclusion in notation is `∃ r, 0 < r ∧ have μ := μX.prod Measure.count; have p := anchoredApplicationDensity μ (fun x => True) Phat phat; have q := applicationDensity μX fun x => True; have laws := applicationLawClass μ (fun x => True) phat r (l * c ^ 2 / 2) (2 * u); have model := coupledApplicationClass laws attTargetLaw; have γ := fun P x => p P (x, false, true) / (p P (x, false, false) + p P (x, false, true)); have α := fun P Q x => q Q x / (p P (x, false, false) + p P (x, false, true)); have χ := fun P Q => ∫ (x : X), γ P x ∂↑Q; have θ := fun P _Q => ∫ (o : X × Bool × Bool), if o.2.2 = true then 1 else 0 ∂(↑P {o | o.2.1 = true})⁻¹ • (↑P).restrict {o | o.2.1 = true} - χ P (attTargetLaw P); have plift := absentPresentation μX Measure.count (fun x => True) Phat phat; have qlift := applicationDensity (μX.prod absentReference) fun x => True; have mlift := absentModel laws attTargetLaw; have χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z) (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q; ApplicationFramework μX absentReference Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift attGammaSlice attAlphaSlice (fun z h => h z) (fun o a => (if o.2.1 = true then 0 else 1) * ((if o.2.2 = true then 1 else 0) - a)) χlift false ∧ ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin ⋯ false ∧ ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin ⋯ false`. -/
theorem Att
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw Phat)) l u)
    (hnondeg : Assumptions.AttSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure X) => ∫ x, γ P x ∂(Q : Measure X)
    let θ := fun (P : ProbabilityMeasure (X × (Bool × Bool))) (_Q : ProbabilityMeasure X) =>
      (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂
        (((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
          (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true})) -
        χ P (attTargetLaw P)
    let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool))
      (fun _ => True) Phat phat
    let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)
    let mlift := absentModel laws attTargetLaw
    let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z)
      (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q
    ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift
      (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift
      attGammaSlice attAlphaSlice (fun z h => h z)
      (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false ∧
    ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  refine ⟨1,by norm_num,?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact AttApplicationComponents.concrete_att_application_framework μX Phat phat hp c l u 1 hc hoverlap hb hnondeg (by norm_num) 0
  · exact AttRateTransportComponents.concrete_att_flat_control_lower_rate μX Phat phat hp c l u 1 hc hoverlap hb hnondeg (by norm_num) ξ cmin hξ hfloor
  · exact AttThetaComponents.concrete_att_flat_att_lower_rate μX Phat phat hp c l u 1 hc hoverlap hb hnondeg (by norm_num) ξ cmin hξ hfloor

end Papers.GeneralFunctional
