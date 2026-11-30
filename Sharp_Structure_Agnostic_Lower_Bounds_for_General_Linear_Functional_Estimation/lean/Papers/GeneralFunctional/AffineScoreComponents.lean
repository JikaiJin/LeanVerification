module
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AffineScoreComponents

/-- Assume [integrability expressed by `Integrable (fun w => ρ w γ*p w) μ`](hyp:hTrue), and [the identity `(∫ w, ρ w γ*p w ∂μ)/(∫ w, p w ∂μ)=0`](hyp:hRoot), and [nonvanishing or inequality `deriv (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) 0 ≠ 0`](hyp:hD), and [the quantified identities and implications `∀ w, ∃ a b : ℝ, ∀ t : ℝ, ρ w t=a*t+b`](hyp:hAffine). Then [The density-weighted slope of an affine score is integrable](goal).

The conclusion in notation is `Integrable (fun w => (ρ w 1 - ρ w 0) * p w) μ`. -/
lemma affine_fiber_slope_integrable {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (p : W → ℝ) (ρ : W → ℝ → ℝ) (γ : ℝ)
    (hTrue : Integrable (fun w => ρ w γ*p w) μ)
    (hRoot : (∫ w, ρ w γ*p w ∂μ)/(∫ w, p w ∂μ)=0)
    (hD : deriv (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) 0 ≠ 0)
    (hAffine : ∀ w, ∃ a b : ℝ, ∀ t : ℝ, ρ w t=a*t+b) :
    Integrable (fun w => (ρ w 1-ρ w 0)*p w) μ := by
  classical
  let F := fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)
  change deriv F 0 ≠ 0 at hD
  have hEx : ∃ s : ℝ, F s ≠ 0 := by
    by_contra h
    push Not at h
    have heq : F=(fun _ => 0) := funext h
    exact hD (by rw [heq]; simp)
  obtain ⟨s,hs⟩ := hEx
  have hs₀ : s ≠ 0 := by
    intro h
    subst s
    exact hs (by simpa only [F,add_zero] using hRoot)
  have hInt : Integrable (fun w => ρ w (γ+s)*p w) μ := by
    apply Integrable.of_integral_ne_zero
    intro h
    exact hs (by dsimp only [F]; rw [h,zero_div])
  have hDiff (w : W) : ρ w (γ+s)-ρ w γ=(ρ w 1-ρ w 0)*s := by
    rw [GeneralUpperBiasComponents.affine_difference _ (hAffine w)]
    congr 1
    ring
  apply ((hInt.sub hTrue).div_const s).congr
  apply Filter.Eventually.of_forall
  intro w
  change (ρ w (γ+s)*p w-ρ w γ*p w)/s=(ρ w 1-ρ w 0)*p w
  rw [← sub_mul,hDiff]
  field_simp

-- keep: Currently unused saved-checkpoint/API compatibility endpoint affine_fiber_scores_integrable in AffineScoreComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [absolute integrability (`Integrable (fun w => ρ w γ * p w) μ`)](hyp:hTrue); [the equality `(∫ (w : W), ρ w γ * p w ∂μ) / ∫ (w : W), p w ∂μ = 0`](hyp:hRoot); [nonvanishing `deriv (fun s => (∫ (w : W), ρ w (γ + s) * p w ∂μ) / ∫ (w : W), p w ∂μ) 0 ≠ 0`](hyp:hD); [the pointwise identities or nonvanishing requirements `∀ (w : W), ∃ a b, ∀ (t : ℝ), ρ w t = a * t + b`](hyp:hAffine). Then [The affine score multiplied by the density is absolutely integrable](goal).

In notation: `Integrable (fun w => ρ w g * p w) μ`. -/
lemma affine_fiber_scores_integrable {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (p : W → ℝ) (ρ : W → ℝ → ℝ) (γ : ℝ)
    (hTrue : Integrable (fun w => ρ w γ*p w) μ)
    (hRoot : (∫ w, ρ w γ*p w ∂μ)/(∫ w, p w ∂μ)=0)
    (hD : deriv (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) 0 ≠ 0)
    (hAffine : ∀ w, ∃ a b : ℝ, ∀ t : ℝ, ρ w t=a*t+b) (g : ℝ) :
    Integrable (fun w => ρ w g*p w) μ := by
  have hk := affine_fiber_slope_integrable μ p ρ γ hTrue hRoot hD hAffine
  apply (hTrue.add (hk.const_mul (g-γ))).congr
  apply Filter.Eventually.of_forall
  intro w
  change ρ w γ*p w+(g-γ)*((ρ w 1-ρ w 0)*p w)=ρ w g*p w
  have hh := GeneralUpperBiasComponents.affine_difference _ (hAffine w) g γ
  have heq : ρ w g=ρ w γ+(ρ w 1-ρ w 0)*(g-γ) := by linarith
  rw [heq]
  ring

/-- Assume [`∫ w, p w ∂μ` is positive](hyp:hm); [`(fun w => ρ w γ*p w)` is integrable under `μ`](hyp:hTrue); [`(∫ w, ρ w γ*p w ∂μ)/(∫ w, p w ∂μ)` equals `0`](hyp:hRoot); [`deriv (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) 0` differs from `0`](hyp:hD); [for every `w`, there exists `a b : ℝ` such that for every `t : ℝ`, `ρ w t` equals `a*t+b`](hyp:hAffine). Then [The normalized affine-score mean at `g` equals its derivative at the root `γ` times `g - γ`](goal). -/
lemma affine_fiber_mean_identity {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (p : W → ℝ) (ρ : W → ℝ → ℝ) (γ : ℝ)
    (hm : 0 < ∫ w, p w ∂μ)
    (hTrue : Integrable (fun w => ρ w γ*p w) μ)
    (hRoot : (∫ w, ρ w γ*p w ∂μ)/(∫ w, p w ∂μ)=0)
    (hD : deriv (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) 0 ≠ 0)
    (hAffine : ∀ w, ∃ a b : ℝ, ∀ t : ℝ, ρ w t=a*t+b) (g : ℝ) :
    (∫ w, ρ w g*p w ∂μ)/(∫ w, p w ∂μ)=
      deriv (fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/(∫ w, p w ∂μ)) 0*(g-γ) := by
  let k := fun w => ρ w 1-ρ w 0
  let m := ∫ w, p w ∂μ
  let F := fun s => (∫ w, ρ w (γ+s)*p w ∂μ)/m
  have hk : Integrable (fun w => k w*p w) μ := affine_fiber_slope_integrable μ p ρ γ hTrue hRoot hD hAffine
  have hIntegral (a : ℝ) : (∫ w, ρ w a*p w ∂μ)=
      (∫ w, ρ w γ*p w ∂μ)+(a-γ)*(∫ w, k w*p w ∂μ) := by
    calc
      _ = ∫ w, ρ w γ*p w+(a-γ)*(k w*p w) ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro w
        have hh := GeneralUpperBiasComponents.affine_difference _ (hAffine w) a γ
        change ρ w a*p w=ρ w γ*p w+(a-γ)*((ρ w 1-ρ w 0)*p w)
        have heq : ρ w a=ρ w γ+(ρ w 1-ρ w 0)*(a-γ) := by linarith
        rw [heq]
        ring
      _ = _ := by rw [integral_add hTrue (hk.const_mul (a-γ)),integral_const_mul]
  have hZero : (∫ w, ρ w γ*p w ∂μ)=0 := by
    have hh := hRoot
    field_simp [hm.ne'] at hh
    simpa only [mul_zero] using hh
  have hF (s : ℝ) : F s=((∫ w, k w*p w ∂μ)/m)*s := by
    dsimp only [F]
    rw [hIntegral,hZero]
    ring
  have hf : HasDerivAt F ((∫ w, k w*p w ∂μ)/m) 0 := by
    rw [show F=(fun s => ((∫ w, k w*p w ∂μ)/m)*s) from funext hF]
    simpa only [Function.id_def,mul_one] using
      (hasDerivAt_id (0 : ℝ)).const_mul ((∫ w, k w*p w ∂μ)/m)
  change (∫ w, ρ w g*p w ∂μ)/m=deriv F 0*(g-γ)
  rw [hf.deriv,hIntegral,hZero]
  ring

end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents

/-- Assume [`p` represents the density of `P` relative to `(μZ.prod μW)`](hyp:hp); [`(fun o => ρ o (γ o.1))` is integrable under `(P : Measure (Z × W))`](hyp:hTrue); [the score at the law-specific regression has zero conditional expectation given the training covariates, almost everywhere under the training law (`Definitions.ScoreMoment P (fun _ => γ) ρ`)](hyp:hScore). Then [The conditional score mean at the regression root is zero almost everywhere under the training marginal](goal). -/
lemma conditional_score_root {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hTrue : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hScore : Definitions.ScoreMoment P (fun _ => γ) ρ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreMean μW p ρ z (γ z)=0 := by
  obtain ⟨g,hg,_hgi,hFactor,hWeighted⟩ := GeneralUpperBiasComponents.density_conditional_factor μZ μW P p
    (fun o => ρ o (γ o.1)) hp hTrue
  have hJoint : ∀ᵐ o ∂(P : Measure (Z × W)), g o.1=0 := by
    change ((P : Measure (Z × W))[fun o => ρ o (γ o.1) |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)]) =ᵐ[(P : Measure (Z × W))] 0 at hScore
    rw [hFactor] at hScore
    change ∀ᵐ o ∂(P : Measure (Z × W)), g o.1=0 at hScore
    exact hScore
  have hG0 : ∀ᵐ z ∂(trainingMarginal P : Measure Z), g z=0 := by
    change ∀ᵐ z ∂(P : Measure (Z × W)).map Prod.fst, g z=0
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hg measurable_const)).mpr hJoint
  have hMarg := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hWeighted.filter_mono hAC.ae_le,hG0] with z hz hg0
  change (∫ w, ρ (z,w) (γ z)*p (z,w) ∂μW)/marginalDensity μW p z=0
  rw [← hz,hg0,zero_mul,zero_div]

end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μZ.prod μW) P p`)](hyp:hp); [absolute integrability (`Integrable (fun o => ρ o (γ o.1)) ↑P`)](hyp:hTrue); [the true-regression conditional score moment equation (`Definitions.ScoreMoment P (fun x => γ) ρ`)](hyp:hScore); [almost-everywhere nonvanishing (`∀ᵐ (z : Z) ∂↑(trainingMarginal P), conditionalScoreDerivative μW p ρ γ z ≠ 0`)](hyp:hNonzero); [affineness of the score in its regression argument (`Assumptions.MixedBiasAffineScore ρ`)](hyp:hAffine). Then [The conditional affine score mean equals its conditional derivative at the regression times the regression difference, almost everywhere under the training marginal](goal).

In notation: `∀ᵐ (z : Z) ∂↑(trainingMarginal P), conditionalScoreMean μW p ρ z (g z) = conditionalScoreDerivative μW p ρ γ z * (g z - γ z)`. -/
lemma conditional_affine_mean_identity {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p : Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (γ g : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p)
    (hTrue : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)))
    (hScore : Definitions.ScoreMoment P (fun _ => γ) ρ)
    (hNonzero : ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreDerivative μW p ρ γ z ≠ 0)
    (hAffine : Assumptions.MixedBiasAffineScore ρ) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      conditionalScoreMean μW p ρ z (g z)=conditionalScoreDerivative μW p ρ γ z*(g z-γ z) := by
  have hRoot := conditional_score_root μZ μW P p ρ γ hp hTrue hScore
  have hMarg := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hTrueWeighted := (GeneralUpperBiasComponents.represented_integrable_iff (μZ.prod μW) P p
    (fun o => ρ o (γ o.1)) hp).mp hTrue
  filter_upwards [hRoot,hTrueWeighted.prod_right_ae.filter_mono hAC.ae_le,hNonzero,
    GeneralUpperBiasComponents.marginal_density_positive μZ μW P p hp] with z hz hInt hD hm
  exact affine_fiber_mean_identity μW (fun w => p (z,w)) (fun w t => ρ (z,w) t) (γ z)
    hm hInt hz hD (fun w => hAffine (z,w)) (g z)
end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents

/-- Assume [finite Lp membership (`MemLp ν 2 ↑(trainingMarginal P)`)](hyp:hν); [the pointwise identities or nonvanishing requirements `∀ (h : ↥(PopulationL2 P)), L h = ∫ (z : Z), ↑↑h z * ν z ∂↑(trainingMarginal P)`](hyp:hL); [L2 membership under every indicated law (`∀ h ∈ H, ∃ (hh : MemLp h 2 ↑(trainingMarginal P)), L (MemLp.toLp h hh) = ∫ (z : Z), m₁ z h ∂↑Q`)](hyp:hExt); [membership `f ∈ H`](hyp:hf); [membership `g ∈ H`](hyp:hg). Then [The representer times the difference of two domain functions is integrable, and its training-marginal integral equals the difference of their target linear-map integrals](goal).

In notation: `Integrable (fun z => ν z * (g z - f z)) ↑(trainingMarginal P) ∧ ∫ (z : Z), m₁ z g ∂↑Q - ∫ (z : Z), m₁ z f ∂↑Q = ∫ (z : Z), ν z * (g z - f z) ∂↑(trainingMarginal P)`. -/
lemma domain_target_difference {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (ν : Z → ℝ)
    (L : StrongDual ℝ (PopulationL2 P))
    (hν : MemLp ν 2 (trainingMarginal P : Measure Z))
    (hL : ∀ h : PopulationL2 P, L h=∫ z, (h : Z → ℝ) z*ν z ∂(trainingMarginal P : Measure Z))
    (hExt : ∀ h ∈ H, ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z),
      L (hh.toLp h)=∫ z, m₁ z h ∂(Q : Measure Z))
    (f g : Z → ℝ) (hf : f ∈ H) (hg : g ∈ H) :
    Integrable (fun z => ν z*(g z-f z)) (trainingMarginal P : Measure Z) ∧
      (∫ z, m₁ z g ∂(Q : Measure Z))-(∫ z, m₁ z f ∂(Q : Measure Z))=
        ∫ z, ν z*(g z-f z) ∂(trainingMarginal P : Measure Z) := by
  have hId (a : Z → ℝ) (ha : a ∈ H) :
      (∫ z, m₁ z a ∂(Q : Measure Z))=∫ z, a z*ν z ∂(trainingMarginal P : Measure Z) := by
    obtain ⟨hA,hLA⟩ := hExt a ha
    rw [← hLA,hL]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp] with z hz
    rw [hz]
  obtain ⟨hF,_hLF⟩ := hExt f hf
  obtain ⟨hG,_hLG⟩ := hExt g hg
  refine ⟨hν.integrable_mul (hG.sub hF),?_⟩
  have hSub : (∫ z, g z*ν z ∂(trainingMarginal P : Measure Z))-
      (∫ z, f z*ν z ∂(trainingMarginal P : Measure Z))=
      ∫ z, g z*ν z-f z*ν z ∂(trainingMarginal P : Measure Z) :=
    (integral_sub (hG.integrable_mul hν) (hF.integrable_mul hν)).symm
  rw [hId g hg,hId f hf,hSub]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by
    change g z*ν z-f z*ν z=ν z*(g z-f z)
    ring)

end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents
/-- With [a dense linear L2 domain containing the true regression, moment linearity, a measurable nonzero score derivative, the almost-everywhere auxiliary quotient, and an L2 representer of one continuous extension agreeing with domain moments for `μW model p γ α νm νρ m₁ ρ H`](hyp:hRiesz); [absolute integrability of domain moments, their training Riesz products, true scores and every ordered cross-law auxiliary times score difference for `model γ α νm m₁ ρ H`](hyp:hInt); [the observation score being affine in its scalar nuisance argument at every observation for `ρ`](hyp:hAffine); [membership of `(P, Q)` in `model`](hyp:hMember); [`(p P)` representing the density of `P` relative to `(μZ.prod μW)`](hyp:hp); [the score at the population nuisance having zero conditional expectation given the covariate projection almost everywhere under the training law for `P γ ρ`](hyp:hScore); [membership of `g` in `H`](hyp:hg), [The conclusion gives absolute integrability of `(fun z => α P Q z * conditionalScoreMean μW (p P) ρ z (g z))` under `↑(trainingMarginal P)` and the equality `Definitions.CsTargetFunctional m₁ γ P Q = ∫ (z : Z), m₁ z g ∂↑Q + ∫ (z : Z), α P Q z * conditionalScoreMean μW (p P) ρ z (g z) ∂↑(trainingMarginal P)`](goal). -/
lemma affine_target_correction {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hRiesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity (μZ.prod μW) P (p P))
    (hScore : Definitions.ScoreMoment P γ ρ) (g : Z → ℝ) (hg : g ∈ H) :
    Integrable (fun z => α P Q z*conditionalScoreMean μW (p P) ρ z (g z)) (trainingMarginal P : Measure Z) ∧
      Definitions.CsTargetFunctional m₁ γ P Q=(∫ z, m₁ z g ∂(Q : Measure Z))+
        ∫ z, α P Q z*conditionalScoreMean μW (p P) ρ z (g z) ∂(trainingMarginal P : Measure Z) := by
  obtain ⟨_hDense,hγ,_hLinear,_hMeas,hNZ,hEq,hα,hν,L,hL,hExt⟩ := hRiesz (P,Q) hMember
  have hNonzero : ∀ᵐ z ∂(trainingMarginal P : Measure Z), conditionalScoreDerivative μW (p P) ρ (γ P) z ≠ 0 := by
    filter_upwards [hNZ,hEq] with z hn he
    rw [← he]
    exact hn
  have hMean := conditional_affine_mean_identity μZ μW P (p P) ρ (γ P) g hp ((hInt (P,Q) hMember).2.1) hScore hNonzero hAffine
  have hDrift := domain_target_difference P Q m₁ H (νm P Q) L hν hL hExt (γ P) g hγ hg
  have hA : (fun z => α P Q z*conditionalScoreMean μW (p P) ρ z (g z)) =ᵐ[(trainingMarginal P : Measure Z)]
      -(fun z => νm P Q z*(g z-γ P z)) := by
    filter_upwards [hMean,hα,hEq,hNZ] with z hm ha he hn
    change α P Q z*conditionalScoreMean μW (p P) ρ z (g z)=-(νm P Q z*(g z-γ P z))
    rw [hm,ha,← he]
    field_simp
  have hAI : Integrable (fun z => α P Q z*conditionalScoreMean μW (p P) ρ z (g z)) (trainingMarginal P : Measure Z) :=
    hDrift.1.neg.congr hA.symm
  refine ⟨hAI,?_⟩
  have hIA : (∫ z, α P Q z*conditionalScoreMean μW (p P) ρ z (g z) ∂(trainingMarginal P : Measure Z))=
      -(∫ z, νm P Q z*(g z-γ P z) ∂(trainingMarginal P : Measure Z)) := by
    rw [integral_congr_ae hA]
    change (∫ z, -(νm P Q z*(g z-γ P z)) ∂(trainingMarginal P : Measure Z))=_
    exact integral_neg _
  change (∫ z, m₁ z (γ P) ∂(Q : Measure Z))=_
  rw [hIA]
  linarith [hDrift.2]
end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents

/-- With [`p` representing the density of `P` relative to `(μZ.prod μW)`](hyp:hp); [absolute integrability of `F` under `↑P`](hyp:hF), [The conclusion gives existence of `v` such that measurability of `v` and absolute integrability of `v` under `↑(trainingMarginal P)` and the equality `(↑P)[F | MeasurableSpace.comap Prod.fst inferInstance] = v ∘ Prod.fst` and for almost every `z` under `μZ`, the equality `v z * marginalDensity μW p z = ∫ (w : W), F (z, w) * p (z, w) ∂μW` and for almost every `z` under `↑(trainingMarginal P)`, the equality `(∫ (w : W), F (z, w) * p (z, w) ∂μW) / marginalDensity μW p z = v z`](goal). -/
lemma conditional_ratio_factor {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p F : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hF : Integrable F (P : Measure (Z × W))) :
    ∃ v : Z → ℝ, Measurable v ∧ Integrable v (trainingMarginal P : Measure Z) ∧
      ((P : Measure (Z × W))[F | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)])=v ∘ Prod.fst ∧
      (∀ᵐ z ∂μZ, v z*marginalDensity μW p z=∫ w, F (z,w)*p (z,w) ∂μW) ∧
      ∀ᵐ z ∂(trainingMarginal P : Measure Z), (∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z=v z := by
  obtain ⟨v,hv,hvi,hFactor,hWeighted⟩ := GeneralUpperBiasComponents.density_conditional_factor μZ μW P p F hp hF
  have hMarg := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hAC : (trainingMarginal P : Measure Z) ≪ μZ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨v,hv,hvi,hFactor,hWeighted,?_⟩
  filter_upwards [hWeighted.filter_mono hAC.ae_le,GeneralUpperBiasComponents.marginal_density_positive μZ μW P p hp] with z hz hm
  exact ((eq_div_iff hm.ne').mpr hz).symm

/-- Assume [the density representation `RepresentsDensity (μZ.prod μW) P p`](hyp:hp), and [the density representation `RepresentsDensity (μZ.prod μW) P q`](hyp:hq), and [integrability expressed by `Integrable F (P : Measure (Z × W))`](hyp:hF). Then [Density versions of the same joint probability law give the same conditional integral ratio almost everywhere under its marginal](goal).

The conclusion in notation is `∀ᵐ (z : Z) ∂↑(trainingMarginal P), (∫ (w : W), F (z, w) * p (z, w) ∂μW) / marginalDensity μW p z = (∫ (w : W), F (z, w) * q (z, w) ∂μW) / marginalDensity μW q z`. -/
lemma conditional_ratio_congr {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p q F : Z × W → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hq : RepresentsDensity (μZ.prod μW) P q)
    (hF : Integrable F (P : Measure (Z × W))) :
    ∀ᵐ z ∂(trainingMarginal P : Measure Z),
      (∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z=
        (∫ w, F (z,w)*q (z,w) ∂μW)/marginalDensity μW q z := by
  obtain ⟨v,hv,_hvi,hFactorV,_hWeightedV,hRatioV⟩ := conditional_ratio_factor μZ μW P p F hp hF
  obtain ⟨u,hu,_hui,hFactorU,_hWeightedU,hRatioU⟩ := conditional_ratio_factor μZ μW P q F hq hF
  have hJoint : ∀ᵐ o ∂(P : Measure (Z × W)), v o.1=u o.1 := by
    apply Filter.Eventually.of_forall
    intro o
    exact congrFun (hFactorV.symm.trans hFactorU) o
  have hEq : ∀ᵐ z ∂(trainingMarginal P : Measure Z), v z=u z := by
    change ∀ᵐ z ∂(P : Measure (Z × W)).map Prod.fst, v z=u z
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hv hu)).mpr hJoint
  filter_upwards [hRatioV,hRatioU,hEq] with z hvz huz he
  exact hvz.trans (he.trans huz.symm)

/-- Assume [`p` represents the density of `P` relative to `(μZ.prod μW)`](hyp:hp); [`F` is integrable under `(P : Measure (Z × W))`](hyp:hF); [`(fun z => a z*((∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z))` is integrable under `(trainingMarginal P : Measure Z)`](hyp:hA). Then [The raw weighted fibre integral is integrable, and its reference integral equals the actual training-marginal integral of the normalized conditional mean times the same weight](goal). -/
lemma weighted_conditional_integral {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (p F : Z × W → ℝ) (a : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hF : Integrable F (P : Measure (Z × W)))
    (hA : Integrable (fun z => a z*((∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z))
      (trainingMarginal P : Measure Z)) :
    Integrable (fun z => a z*(∫ w, F (z,w)*p (z,w) ∂μW)) μZ ∧
      (∫ z, a z*((∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z) ∂(trainingMarginal P : Measure Z))=
        ∫ z, a z*(∫ w, F (z,w)*p (z,w) ∂μW) ∂μZ := by
  obtain ⟨v,_hv,_hvi,_hFactor,hWeighted,hRatio⟩ := conditional_ratio_factor μZ μW P p F hp hF
  have hAE : (fun z => a z*((∫ w, F (z,w)*p (z,w) ∂μW)/marginalDensity μW p z)) =ᵐ[(trainingMarginal P : Measure Z)]
      (fun z => a z*v z) := hRatio.mono (fun z hz => congrArg (fun x => a z*x) hz)
  have hVI : Integrable (fun z => a z*v z) (trainingMarginal P : Measure Z) := hA.congr hAE
  have hMarg := GeneralUpperBiasComponents.marginal_represents μZ μW P p hp
  have hRef := (GeneralUpperBiasComponents.represented_integrable_iff μZ (trainingMarginal P)
    (marginalDensity μW p) (fun z => a z*v z) hMarg).mp hVI
  have hOuter : (fun z => (a z*v z)*marginalDensity μW p z) =ᵐ[μZ]
      (fun z => a z*(∫ w, F (z,w)*p (z,w) ∂μW)) := by
    filter_upwards [hWeighted] with z hz
    rw [mul_assoc,hz]
  refine ⟨hRef.congr hOuter,?_⟩
  calc
    _ = ∫ z, a z*v z ∂(trainingMarginal P : Measure Z) := integral_congr_ae hAE
    _ = ∫ z, (a z*v z)*marginalDensity μW p z ∂μZ :=
      GeneralUpperBiasComponents.represented_integral μZ (trainingMarginal P) (marginalDensity μW p) (fun z => a z*v z) hMarg
    _ = _ := integral_congr_ae hOuter

end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents

/-- Assume [the test domain is dense and contains the regression, its operators are linear there, the score derivative is measurable and nonzero almost everywhere, and the auxiliary is the negative Riesz coefficient divided by that derivative with the stated L2 continuous dual pairing (`Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ H`)](hyp:hRiesz); [the domain operator values, Riesz products, score at the true regression, and every ordered pair of model-law auxiliary-score differences are integrable under their specified actual laws (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H`)](hyp:hInt); [the score `ρ` is affine in its real nuisance argument](hyp:hAffine); [`(P,Q)` belongs to `model`](hyp:hMember); [`(p P)` represents the density of `P` relative to `(μZ.prod μW)`](hyp:hp); [the score at the law-specific regression has zero conditional expectation given the training covariates, almost everywhere under the training law (`Definitions.ScoreMoment P γ ρ`)](hyp:hScore); [`g` belongs to `H`](hyp:hg); [`pRaw` represents the density of `P` relative to `(μZ.prod μW)`](hyp:hRaw); [`(fun o => ρ o (g o.1))` is integrable under `(P : Measure (Z × W))`](hyp:hF); [`α P Q` equals `a` almost everywhere under `(trainingMarginal P : Measure Z)`](hyp:hA). Then [The raw score-correction integral is integrable, and the target equals the operator integral at `g` plus the raw density-weighted score correction](goal). -/
lemma affine_target_raw_correction {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hRiesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity (μZ.prod μW) P (p P))
    (hScore : Definitions.ScoreMoment P γ ρ) (g : Z → ℝ) (hg : g ∈ H)
    (pRaw : Z × W → ℝ) (hRaw : RepresentsDensity (μZ.prod μW) P pRaw)
    (hF : Integrable (fun o => ρ o (g o.1)) (P : Measure (Z × W)))
    (a : Z → ℝ) (hA : α P Q =ᵐ[(trainingMarginal P : Measure Z)] a) :
    Integrable (fun z => a z*(∫ w, ρ (z,w) (g z)*pRaw (z,w) ∂μW)) μZ ∧
      Definitions.CsTargetFunctional m₁ γ P Q=(∫ z, m₁ z g ∂(Q : Measure Z))+
        ∫ z, a z*(∫ w, ρ (z,w) (g z)*pRaw (z,w) ∂μW) ∂μZ := by
  have hBase := affine_target_correction μZ μW model p γ α νm νρ m₁ ρ H hRiesz hInt hAffine P Q hMember hp hScore g hg
  have hMean := conditional_ratio_congr μZ μW P (p P) pRaw (fun o => ρ o (g o.1)) hp hRaw hF
  have hAE : (fun z => α P Q z*conditionalScoreMean μW (p P) ρ z (g z)) =ᵐ[(trainingMarginal P : Measure Z)]
      (fun z => a z*conditionalScoreMean μW pRaw ρ z (g z)) := by
    filter_upwards [hMean,hA] with z hm ha
    change conditionalScoreMean μW (p P) ρ z (g z)=conditionalScoreMean μW pRaw ρ z (g z) at hm
    rw [ha,hm]
  have hWeighted := hBase.1.congr hAE
  have hOut := weighted_conditional_integral μZ μW P pRaw (fun o => ρ o (g o.1)) a hRaw hF hWeighted
  have hI : (∫ z, α P Q z*conditionalScoreMean μW (p P) ρ z (g z) ∂(trainingMarginal P : Measure Z))=
      ∫ z, a z*(∫ w, ρ (z,w) (g z)*pRaw (z,w) ∂μW) ∂μZ :=
    (integral_congr_ae hAE).trans hOut.2
  exact ⟨hOut.1,hBase.2.trans (congrArg (fun x => (∫ z, m₁ z g ∂(Q : Measure Z))+x) hI)⟩

end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents

/-- Assume [integrability expressed by `Integrable (fun o => F o*p o) (μZ.prod μW)`](hyp:hp), and [integrability expressed by `Integrable (fun o => F o*q o) (μZ.prod μW)`](hyp:hq), and [integrability expressed by `Integrable (fun z => a z*(∫ w, F (z,w)*p (z,w) ∂μW)) μZ`](hyp:hap), and [integrability expressed by `Integrable (fun z => a z*(∫ w, F (z,w)*q (z,w) ∂μW)) μZ`](hyp:haq). Then [The weighted iterated integral of a linear combination of two densities is integrable and equals the same linear combination of their weighted iterated integrals](goal).

The conclusion in notation is `Integrable (fun z => a z * ∫ (w : W), F (z, w) * (c * p (z, w) + d * q (z, w)) ∂μW) μZ ∧ ∫ (z : Z), a z * ∫ (w : W), F (z, w) * (c * p (z, w) + d * q (z, w)) ∂μW ∂μZ = c * ∫ (z : Z), a z * ∫ (w : W), F (z, w) * p (z, w) ∂μW ∂μZ + d * ∫ (z : Z), a z * ∫ (w : W), F (z, w) * q (z, w) ∂μW ∂μZ`. -/
lemma iterated_density_linear {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (F p q : Z × W → ℝ) (a : Z → ℝ) (c d : ℝ)
    (hp : Integrable (fun o => F o*p o) (μZ.prod μW))
    (hq : Integrable (fun o => F o*q o) (μZ.prod μW))
    (hap : Integrable (fun z => a z*(∫ w, F (z,w)*p (z,w) ∂μW)) μZ)
    (haq : Integrable (fun z => a z*(∫ w, F (z,w)*q (z,w) ∂μW)) μZ) :
    Integrable (fun z => a z*(∫ w, F (z,w)*(c*p (z,w)+d*q (z,w)) ∂μW)) μZ ∧
      (∫ z, a z*(∫ w, F (z,w)*(c*p (z,w)+d*q (z,w)) ∂μW) ∂μZ)=
        c*(∫ z, a z*(∫ w, F (z,w)*p (z,w) ∂μW) ∂μZ)+
        d*(∫ z, a z*(∫ w, F (z,w)*q (z,w) ∂μW) ∂μZ) := by
  have hInner : ∀ᵐ z ∂μZ,
      (∫ w, F (z,w)*(c*p (z,w)+d*q (z,w)) ∂μW)=
        c*(∫ w, F (z,w)*p (z,w) ∂μW)+d*(∫ w, F (z,w)*q (z,w) ∂μW) := by
    filter_upwards [hp.prod_right_ae,hq.prod_right_ae] with z hpz hqz
    calc
      _ = ∫ w, c*(F (z,w)*p (z,w))+d*(F (z,w)*q (z,w)) ∂μW := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun w => by ring)
      _ = _ := by rw [integral_add (hpz.const_mul c) (hqz.const_mul d),integral_const_mul,integral_const_mul]
  have hOuter : (fun z => a z*(∫ w, F (z,w)*(c*p (z,w)+d*q (z,w)) ∂μW)) =ᵐ[μZ]
      (fun z => c*(a z*(∫ w, F (z,w)*p (z,w) ∂μW))+d*(a z*(∫ w, F (z,w)*q (z,w) ∂μW))) := by
    filter_upwards [hInner] with z hz
    rw [hz]
    ring
  refine ⟨((hap.const_mul c).add (haq.const_mul d)).congr hOuter.symm,?_⟩
  rw [integral_congr_ae hOuter,integral_add (hap.const_mul c) (haq.const_mul d),integral_const_mul,integral_const_mul]

end Papers.GeneralFunctional.AffineScoreComponents

namespace Papers.GeneralFunctional.AffineScoreComponents

/-- With [on every model pair, a dense linear domain containing the regression and supporting moment linearity, a measurable score-derivative version that agrees with the density-defined derivative and is nonzero almost everywhere under the training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer giving a continuous extension of all domain target pairings](hyp:hRiesz); [absolute integrability of domain moments, their training Riesz products, true scores and every ordered cross-law auxiliary times score difference for `model γ α νm m₁ ρ H`](hyp:hInt); [the observation score being affine in its scalar nuisance argument at every observation for `ρ`](hyp:hAffine); [strict positivity of `a₀`](hyp:ha₀); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, membership of `(P t, Q t)` in `model`](hyp:hMember); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, `(p (P t))` representing the density of `(P t)` relative to `(μZ.prod μW)`](hyp:hSel); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, `(Definitions.affineDensity p₀ dp t)` representing the density of `(P t)` relative to `(μZ.prod μW)`](hyp:hP); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, `(Definitions.affineDensity q₀ dq t)` representing the density of `(Q t)` relative to `μZ`](hyp:hQ); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, the score at the population nuisance having zero conditional expectation given the covariate projection almost everywhere under the training law for `(P t) γ ρ`](hyp:hScore); [membership of `g` in `H`](hyp:hg); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, absolute integrability of `(fun o => ρ o (g o.1))` under `↑(P t)`](hyp:hF); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, almost-everywhere equality of `α (P t) (Q t)` and `w` under `↑(trainingMarginal (P t))`](hyp:hA), [The conclusion gives existence of `A B` such that for every `(t : ℝ)`, whenever the bound `|t| ≤ a₀`, the equality `Definitions.CsTargetFunctional m₁ γ (P t) (Q t) = A * t + B`](goal). -/
lemma target_affine_on_alpha_invariant_path {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (ρ : Z × W → ℝ → ℝ) (H : Set (Z → ℝ))
    (hRiesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ H)
    (hInt : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ H)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (P : ℝ → ProbabilityMeasure (Z × W)) (Q : ℝ → ProbabilityMeasure Z)
    (p₀ dp : Z × W → ℝ) (q₀ dq : Z → ℝ) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hMember : ∀ t : ℝ, |t| ≤ a₀ → (P t,Q t) ∈ model)
    (hSel : ∀ t : ℝ, |t| ≤ a₀ → RepresentsDensity (μZ.prod μW) (P t) (p (P t)))
    (hP : ∀ t : ℝ, |t| ≤ a₀ → RepresentsDensity (μZ.prod μW) (P t) (Definitions.affineDensity p₀ dp t))
    (hQ : ∀ t : ℝ, |t| ≤ a₀ → RepresentsDensity μZ (Q t) (Definitions.affineDensity q₀ dq t))
    (hScore : ∀ t : ℝ, |t| ≤ a₀ → Definitions.ScoreMoment (P t) γ ρ)
    (g : Z → ℝ) (hg : g ∈ H)
    (hF : ∀ t : ℝ, |t| ≤ a₀ → Integrable (fun o => ρ o (g o.1)) (P t : Measure (Z × W)))
    (w : Z → ℝ) (hA : ∀ t : ℝ, |t| ≤ a₀ → α (P t) (Q t) =ᵐ[(trainingMarginal (P t) : Measure Z)] w) :
    ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ a₀ → Definitions.CsTargetFunctional m₁ γ (P t) (Q t)=A*t+B := by
  let F := fun o : Z × W => ρ o (g o.1)
  let X := fun t => Definitions.CsTargetFunctional m₁ γ (P t) (Q t)
  let M := fun t => ∫ z, m₁ z g ∂(Q t : Measure Z)
  let R := fun t => ∫ z, w z*(∫ v, F (z,v)*Definitions.affineDensity p₀ dp t (z,v) ∂μW) ∂μZ
  have hCorr (t : ℝ) (ht : |t| ≤ a₀) := affine_target_raw_correction μZ μW model p γ α νm νρ m₁ ρ H
    hRiesz hInt hAffine (P t) (Q t) (hMember t ht) (hSel t ht) (hScore t ht) g hg
    (Definitions.affineDensity p₀ dp t) (hP t ht) (hF t ht) w (hA t ht)
  have hId (t : ℝ) (ht : |t| ≤ a₀) : X t=M t+R t := (hCorr t ht).2
  have hm : |(-a₀)| ≤ a₀ := by rw [abs_neg,abs_of_pos ha₀]
  have hp : |a₀| ≤ a₀ := by rw [abs_of_pos ha₀]
  let pm := Definitions.affineDensity p₀ dp (-a₀)
  let pp := Definitions.affineDensity p₀ dp a₀
  let qm := Definitions.affineDensity q₀ dq (-a₀)
  let qp := Definitions.affineDensity q₀ dq a₀
  have hFm : Integrable (fun o => F o*pm o) (μZ.prod μW) :=
    (GeneralUpperBiasComponents.represented_integrable_iff (μZ.prod μW) (P (-a₀)) pm F (hP (-a₀) hm)).mp (hF (-a₀) hm)
  have hFp : Integrable (fun o => F o*pp o) (μZ.prod μW) :=
    (GeneralUpperBiasComponents.represented_integrable_iff (μZ.prod μW) (P a₀) pp F (hP a₀ hp)).mp (hF a₀ hp)
  have hGm := (GeneralUpperBiasComponents.represented_integrable_iff μZ (Q (-a₀)) qm (fun z => m₁ z g) (hQ (-a₀) hm)).mp
    (((hInt (P (-a₀),Q (-a₀)) (hMember (-a₀) hm)).1 g hg).1)
  have hGp := (GeneralUpperBiasComponents.represented_integrable_iff μZ (Q a₀) qp (fun z => m₁ z g) (hQ a₀ hp)).mp
    (((hInt (P a₀,Q a₀) (hMember a₀ hp)).1 g hg).1)
  refine ⟨(X a₀-X (-a₀))/(2*a₀),(X a₀+X (-a₀))/2,?_⟩
  intro t ht
  let c := (a₀-t)/(2*a₀)
  let d := (a₀+t)/(2*a₀)
  have hPeq : (fun o => c*pm o+d*pp o)=Definitions.affineDensity p₀ dp t := by
    funext o
    dsimp only [c,d,pm,pp,Definitions.affineDensity]
    field_simp [ha₀.ne']
    ring
  have hQeq : (fun z => c*qm z+d*qp z)=Definitions.affineDensity q₀ dq t := by
    funext z
    dsimp only [c,d,qm,qp,Definitions.affineDensity]
    field_simp [ha₀.ne']
    ring
  have hLin := iterated_density_linear μZ μW F pm pp w c d hFm hFp (hCorr (-a₀) hm).1 (hCorr a₀ hp).1
  have hReplace : (fun z => w z*(∫ v, F (z,v)*(c*pm (z,v)+d*pp (z,v)) ∂μW))=
      (fun z => w z*(∫ v, F (z,v)*Definitions.affineDensity p₀ dp t (z,v) ∂μW)) := by
    funext z
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun v => congrArg (fun x => F (z,v)*x) (congrFun hPeq (z,v)))
  rw [hReplace] at hLin
  have hR : R t=c*R (-a₀)+d*R a₀ := hLin.2
  have hLQ : (∫ z, m₁ z g*Definitions.affineDensity q₀ dq t z ∂μZ)=
      c*(∫ z, m₁ z g*qm z ∂μZ)+d*(∫ z, m₁ z g*qp z ∂μZ) := by
    calc
      _ = ∫ z, m₁ z g*(c*qm z+d*qp z) ∂μZ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => congrArg (fun x => m₁ z g*x) (congrFun hQeq z).symm)
      _ = ∫ z, c*(m₁ z g*qm z)+d*(m₁ z g*qp z) ∂μZ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by ring)
      _ = _ := by rw [integral_add (hGm.const_mul c) (hGp.const_mul d),integral_const_mul,integral_const_mul]
  have hM : M t=c*M (-a₀)+d*M a₀ := by
    dsimp only [M]
    rw [GeneralUpperBiasComponents.represented_integral μZ (Q t) (Definitions.affineDensity q₀ dq t) (fun z => m₁ z g) (hQ t ht),
      GeneralUpperBiasComponents.represented_integral μZ (Q (-a₀)) qm (fun z => m₁ z g) (hQ (-a₀) hm),
      GeneralUpperBiasComponents.represented_integral μZ (Q a₀) qp (fun z => m₁ z g) (hQ a₀ hp)]
    exact hLQ
  have hX : X t=c*X (-a₀)+d*X a₀ := by
    rw [hId t ht,hM,hR,hId (-a₀) hm,hId a₀ hp]
    ring
  change X t=_
  rw [hX]
  dsimp only [c,d]
  field_simp [ha₀.ne']
  ring

end Papers.GeneralFunctional.AffineScoreComponents
