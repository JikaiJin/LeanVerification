module
public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.ApplicationDensityComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.TargetDifferentialComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteApplicationComponents

/-- Assume [`m` is positive](hyp:hm); [`c` is positive](hyp:hc); [`c` is at most `b/m` and `b/m` is at most `1-c`](hyp:h). Then [Both split masses are positive, are at least `c * m`, and are at most `m`](goal). -/
lemma binary_split_bounds (m b c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (h : c ≤ b/m ∧ b/m ≤ 1-c) :
    0 < b ∧ 0 < m-b ∧ c*m ≤ b ∧ c*m ≤ m-b ∧ b ≤ m ∧ m-b ≤ m := by
  have hlo := (le_div_iff₀ hm).mp h.1
  have hup := (div_le_iff₀ hm).mp h.2
  have hcm := mul_pos hc hm
  constructor
  · linarith
  constructor
  · nlinarith
  constructor
  · exact hlo
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Assume [positivity of `c`](hyp:hc); [overlap bounds for the anchor propensity and both outcome regressions (`Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c`)](hyp:hOverlap); [the positive lower and finite upper anchor covariate-density bounds (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u`)](hyp:hMarginal). Then [Each arm mass lies between the overlap constant times the covariate mass and the covariate mass, and is strictly positive](goal).

In notation: `c * binaryCovariateMass p x ≤ binaryTreatmentMass p x d ∧ binaryTreatmentMass p x d ≤ binaryCovariateMass p x ∧ 0 < binaryTreatmentMass p x d`. -/
lemma binary_arm_mass_bounds {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (c l u : ℝ) (hc : 0 < c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u)
    (x : X) (d : Bool) :
    c*binaryCovariateMass p x ≤ binaryTreatmentMass p x d ∧
      binaryTreatmentMass p x d ≤ binaryCovariateMass p x ∧ 0 < binaryTreatmentMass p x d := by
  have hm : 0 < binaryCovariateMass p x := lt_of_lt_of_le hMarginal.1 (hMarginal.2.2 x).1
  have hSplit := binary_split_bounds (binaryCovariateMass p x) (binaryTreatmentMass p x true) c hm hc (hOverlap.1 x)
  obtain ⟨ht,hf,hlt,hlf,hut,huf⟩ := hSplit
  have hFalse : binaryTreatmentMass p x false=binaryCovariateMass p x-binaryTreatmentMass p x true := by
    unfold binaryCovariateMass
    ring
  cases d
  · rw [hFalse]
    exact ⟨hlf,huf,hf⟩
  · exact ⟨hlt,hut,ht⟩

/-- With [the overlap constant lying strictly between zero and one half for `c`](hyp:hc); [pointwise bounds between c and 1-c for the propensity and both arm regressions for `(binaryPropensity p) (binaryArmMean p) c`](hyp:hOverlap); [positive lower and upper constants bounding the covariate density at every point for `(binaryCovariateMass p) l u`](hyp:hMarginal), [The bound `l * c ^ 2 ≤ p ((x, d), y) ∧ p ((x, d), y) ≤ u` holds](goal). -/
lemma anchor_binary_cell_bounds {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (c l u : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity p) (binaryArmMean p) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass p) l u) :
    ∀ x d y, l*c^2 ≤ p ((x,d),y) ∧ p ((x,d),y) ≤ u := by
  intro x d y
  have hArm := binary_arm_mass_bounds p c l u hc.1 hOverlap hMarginal x d
  have hSplit := binary_split_bounds (binaryTreatmentMass p x d) (p ((x,d),true)) c hArm.2.2 hc.1
    (hOverlap.2 d x)
  obtain ⟨_ht,_hf,hlt,hlf,hut,huf⟩ := hSplit
  have hCell : c*binaryTreatmentMass p x d ≤ p ((x,d),y) ∧ p ((x,d),y) ≤ binaryTreatmentMass p x d := by
    cases y
    · have hFalse : p ((x,d),false)=binaryTreatmentMass p x d-p ((x,d),true) := by
        unfold binaryTreatmentMass
        ring
      rw [hFalse]
      exact ⟨hlf,huf⟩
    · exact ⟨hlt,hut⟩
  constructor
  · calc
      l*c^2 = c*(c*l) := by ring
      _ ≤ c*(c*binaryCovariateMass p x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMarginal.2.2 x).1 hc.1.le) hc.1.le
      _ ≤ c*binaryTreatmentMass p x d := mul_le_mul_of_nonneg_left hArm.1 hc.1.le
      _ ≤ p ((x,d),y) := hCell.1
  · exact hCell.2.trans (hArm.2.1.trans (hMarginal.2.2 x).2)
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents

/-- Assume [the density representation `RepresentsDensity μ Phat phat`](hyp:hAnchor), and [the density representation `RepresentsDensity μ P p`](hyp:hp). Then [The anchored density selector agrees almost everywhere with a density representing the same law](goal).

The conclusion in notation is `anchoredApplicationDensity μ regular Phat phat P =ᵐ[μ] p`. -/
lemma anchored_application_density_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (regular : (E → ℝ) → Prop)
    (Phat : ProbabilityMeasure E) (phat : E → ℝ) (hAnchor : RepresentsDensity μ Phat phat)
    (P : ProbabilityMeasure E) (p : E → ℝ) (hp : RepresentsDensity μ P p) :
    anchoredApplicationDensity μ regular Phat phat P =ᵐ[μ] p := by
  classical
  by_cases h : P=Phat
  · subst P
    simpa [anchoredApplicationDensity] using
      (ApplicationDensityComponents.density_rn_toReal_ae μ Phat phat hAnchor).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae μ Phat p hp)
  · simpa only [anchoredApplicationDensity,if_neg h] using
      ApplicationDensityComponents.application_density_ae μ regular P p hp

/-- With [`phat` representing the density of `Phat` relative to `μ`](hyp:hAnchor); [`p` representing the density of `P` relative to `μ`](hyp:hp), [The conclusion gives `(anchoredApplicationDensity μ regular Phat phat P)` representing the density of `P` relative to `μ`](goal). -/
lemma anchored_application_density_represents {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (regular : (E → ℝ) → Prop)
    (Phat : ProbabilityMeasure E) (phat : E → ℝ) (hAnchor : RepresentsDensity μ Phat phat)
    (P : ProbabilityMeasure E) (p : E → ℝ) (hp : RepresentsDensity μ P p) :
    RepresentsDensity μ P (anchoredApplicationDensity μ regular Phat phat P) := by
  classical
  by_cases h : P=Phat
  · subst P
    simpa [anchoredApplicationDensity] using hAnchor
  · simpa only [anchoredApplicationDensity,if_neg h] using
      ApplicationDensityComponents.application_density_represents μ regular P p hp

/-- [The conclusion gives real convexity of the raw slice class and absolute integrability of every member under the dose-outcome reference for `Measure.count Measure.count (binarySliceClass l u)`](goal). -/
lemma binary_slice_class_convex (l u : ℝ) :
    Assumptions.SliceClassConvex (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) := by
  constructor
  · intro f hf g hg a b ha hb hab dy
    change l/2 ≤ a*f dy+b*g dy ∧ a*f dy+b*g dy ≤ 2*u
    have hL : a*(l/2)+b*(l/2)=l/2 := by rw [← add_mul,hab,one_mul]
    have hU : a*(2*u)+b*(2*u)=2*u := by rw [← add_mul,hab,one_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hf dy).1 ha,mul_le_mul_of_nonneg_left (hg dy).1 hb]
    · linarith [mul_le_mul_of_nonneg_left (hf dy).2 ha,mul_le_mul_of_nonneg_left (hg dy).2 hb]
  · intro f _hf
    exact Integrable.of_finite

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference μX) Phat phat`)](hyp:hp); [the positive ATE overlap constant below one half (`Assumptions.AteConstant c`)](hyp:hc); [overlap bounds for the anchor propensity and both outcome regressions (`Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c`)](hyp:hOverlap); [the positive lower and finite upper anchor covariate-density bounds (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) l u`)](hyp:hMarginal). Then [The anchor binary law belongs to the binary local-law class](goal).

In notation: `Phat ∈ binaryLocalLaws μX phat r (l * c ^ 2) u`. -/
lemma anchor_binary_law_mem {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c l u r : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) l u) :
    Phat ∈ binaryLocalLaws μX phat r (l*c^2) u := by
  refine ⟨phat,hp,True.intro,?_,?_⟩
  · change eLpNorm (fun o => phat o-phat o) ⊤ (binaryReference μX) ≤ ENNReal.ofReal r
    have hZero : (fun o => phat o-phat o)=(0 : (X × Bool) × Bool → ℝ) := by
      funext o
      exact sub_self _
    rw [hZero,eLpNorm_zero]
    exact bot_le
  · have hBounds := anchor_binary_cell_bounds phat c l u hc hOverlap hMarginal
    have hl : 0 ≤ l*c^2 := mul_nonneg hMarginal.1.le (sq_nonneg c)
    exact ae_of_all _ fun o => ⟨(by linarith [hl,(hBounds o.1.1 o.1.2 o.2).1]),
      (hBounds o.1.1 o.1.2 o.2).2.trans (by linarith [hMarginal.2.1])⟩

/-- With [`phat` representing the density of `Phat` relative to `(binaryReference μX)`](hyp:hAnchor); [membership of `P` in `binaryLocalLaws μX phat r l u`](hyp:hP), [The conclusion gives `(binaryPresentation μX Phat phat P)` representing the density of `P` relative to `(binaryReference μX)` and the bound `densityDistance (binaryReference μX) (binaryPresentation μX Phat phat P) phat ≤ ENNReal.ofReal r` and for almost every `o` under `binaryReference μX`, the bound `l / 2 ≤ binaryPresentation μX Phat phat P o` and the bound `binaryPresentation μX Phat phat P o ≤ 2 * u`](goal). -/
lemma binary_candidate_presentation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hAnchor : RepresentsDensity (binaryReference μX) Phat phat)
    (r l u : ℝ) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hP : P ∈ binaryLocalLaws μX phat r l u) :
    RepresentsDensity (binaryReference μX) P (binaryPresentation μX Phat phat P) ∧
    densityDistance (binaryReference μX) (binaryPresentation μX Phat phat P) phat ≤ ENNReal.ofReal r ∧
    (∀ᵐ o ∂binaryReference μX, l/2 ≤ binaryPresentation μX Phat phat P o ∧ binaryPresentation μX Phat phat P o ≤ 2*u) := by
  let : SigmaFinite (binaryReference μX) := by
    unfold binaryReference
    infer_instance
  obtain ⟨p,hp,_hRegular,hDist,hBounds⟩ := hP
  have hAE := anchored_application_density_ae (binaryReference μX) (fun _ => True) Phat phat hAnchor P p hp
  refine ⟨anchored_application_density_represents (binaryReference μX) (fun _ => True) Phat phat hAnchor P p hp,?_,?_⟩
  · have hDiff : (fun o => binaryPresentation μX Phat phat P o-phat o) =ᵐ[binaryReference μX] (fun o => p o-phat o) :=
      hAE.sub (Filter.EventuallyEq.refl _ _)
    exact (eLpNorm_congr_ae hDiff).trans_le hDist
  · filter_upwards [hAE,hBounds] with o ho hb
    rw [show binaryPresentation μX Phat phat P o=p o from ho]
    exact hb

/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hAnchor), and [membership or inclusion `(P,Q) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u)`](hyp:hPQ). Then [The selected binary candidate densities give an admissible presentation of the candidate pair](goal).

The conclusion in notation is `Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) P Q (binaryPresentation μX Phat phat P) (applicationDensity (μX.prod Measure.count) (fun x => True) Q)`. -/
lemma binary_candidate_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hAnchor : RepresentsDensity (binaryReference μX) Phat phat)
    (r l u : ℝ) (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (hPQ : (P,Q) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u)) :
    Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) P Q
      (binaryPresentation μX Phat phat P)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Q) := by
  have hMember := hPQ
  obtain ⟨hP,hQ⟩ := hPQ
  change Q=trainingMarginal P at hQ
  obtain ⟨hRep,_hDist,hBounds⟩ := binary_candidate_presentation μX Phat phat hAnchor r l u P hP
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P (binaryPresentation μX Phat phat P) hRep
  have hRepQ : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Q
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Q) := by
    rw [hQ]
    exact ApplicationDensityComponents.application_density_represents _ (fun _ => True) _ _ hMarg
  refine ⟨hMember,hRep,hRepQ,?_⟩
  have hFirst := (Measure.ae_ae_of_ae_prod hBounds).mono fun z hz => Measure.ae_count_iff.mp hz
  have hSecond := Measure.ae_ae_of_ae_prod hFirst
  filter_upwards [hSecond] with x hx
  refine ⟨?_,Integrable.of_finite,Integrable.of_finite⟩
  intro dy
  exact (Measure.ae_count_iff.mp hx) dy.1 dy.2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ate_radius_exists in AteApplicationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`c` is positive](hyp:hc); [`l` is positive](hyp:hl). Then [There exists a positive radius at most both `l * c ^ 2 / 2` and `c * l / 24`](goal). -/
lemma ate_radius_exists (c l : ℝ) (hc : 0 < c) (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ r ≤ min (l*c^2/2) (c*l/24) := by
  have hR : 0 < min (l*c^2/2) (c*l/24) := lt_min (by positivity) (by positivity)
  exact ⟨min (l*c^2/2) (c*l/24)/2,by positivity,by linarith⟩
end Papers.GeneralFunctional.AteApplicationComponents

namespace Papers.GeneralFunctional.AteApplicationComponents
/-- [The outcome-integrated binary density equals the corresponding binary treatment mass](goal).

In notation: `marginalDensity Measure.count p = fun z => binaryTreatmentMass p z.1 z.2`. -/
lemma binary_marginal_density {X : Type*} (p : (X × Bool) × Bool → ℝ) :
    marginalDensity (Measure.count : Measure Bool) p=(fun z => binaryTreatmentMass p z.1 z.2) := by
  funext z
  simp [marginalDensity,binaryTreatmentMass,integral_count,Fintype.univ_bool,add_comm]

/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hp), and [the overlap constant strictly between zero and one half (`Assumptions.AteConstant c`)](hyp:hc), and [the anchor propensity and both outcome-arm means bounded between the overlap constant and its complement at every covariate (`Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c`)](hyp:hOverlap), and [positive pointwise lower and upper bounds for the anchor covariate density (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) l u`)](hyp:hMarginal). Then [The anchor binary presentation is admissible for the specified no-shift local model and adjusted lower density bound](goal).

The conclusion in notation is `Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass (l * c ^ 2) u) (noShiftLocalModel (binaryLocalLaws μX phat r (l * c ^ 2) u)) Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat Phat) (applicationDensity (μX.prod Measure.count) (fun x => True) (trainingMarginal Phat))`. -/
lemma anchor_binary_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c l u r : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) l u) :
    Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass (l*c^2) u) (noShiftLocalModel (binaryLocalLaws μX phat r (l*c^2) u))
      Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat Phat)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)) := by
  apply binary_candidate_admissible μX Phat phat hp r (l*c^2) u Phat (trainingMarginal Phat)
  exact ⟨anchor_binary_law_mem μX Phat phat hp c l u r hc hOverlap hMarginal,rfl⟩

/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [the overlap constant lies strictly between zero and one half (`Assumptions.AteConstant c`)](hyp:hc); [the propensity and both arm means lie pointwise between the overlap margin and one minus that margin (`Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c`)](hyp:hOverlap); [both density-bound constants are positive and bound the covariate density at every point (`Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) l u`)](hyp:hMarginal). Then [Both actual binary anchor densities satisfy the common positive lower and finite upper density-bound condition](goal). -/
lemma anchor_binary_density_bounded {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c l u : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) l u) :
    Assumptions.DensityBounded (binaryReference μX) (μX.prod (Measure.count : Measure Bool))
      Phat (trainingMarginal Phat) (binaryPresentation μX Phat phat Phat)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)) := by
  classical
  have hP : binaryPresentation μX Phat phat Phat=phat := by
    simp [binaryPresentation,anchoredApplicationDensity]
  rw [hP]
  have hBounds := anchor_binary_cell_bounds phat c l u hc hOverlap hMarginal
  have hb₀ : 0 < l*c^2 := mul_pos hMarginal.1 (sq_pos_of_pos hc.1)
  obtain ⟨o⟩ := Phat.nonempty
  have hb₁ : l*c^2 ≤ 2*u := (hBounds o.1.1 o.1.2 o.2).1.trans
    ((hBounds o.1.1 o.1.2 o.2).2.trans (by linarith [hMarginal.2.1]))
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) Phat phat hp
  have hQ := ApplicationDensityComponents.application_density_represents (μX.prod (Measure.count : Measure Bool))
    (fun _ => True) (trainingMarginal Phat) _ hMarg
  have hAE := (ApplicationDensityComponents.application_density_ae (μX.prod (Measure.count : Measure Bool))
    (fun _ => True) (trainingMarginal Phat) _ hMarg).trans
      (Filter.EventuallyEq.of_eq (binary_marginal_density phat))
  refine ⟨l*c^2,2*u,hp,hQ,hb₀,hb₁,?_,?_⟩
  · exact ae_of_all _ fun o => ⟨(hBounds o.1.1 o.1.2 o.2).1,
      (hBounds o.1.1 o.1.2 o.2).2.trans (by linarith [hMarginal.2.1])⟩
  · filter_upwards [hAE] with z hz
    rw [hz]
    unfold binaryTreatmentMass
    constructor <;> linarith [(hBounds z.1 z.2 false).1,(hBounds z.1 z.2 false).2,
      (hBounds z.1 z.2 true).1,(hBounds z.1 z.2 true).2]

/-- Assume [nonvanishing `binaryTreatmentMass p z.1 z.2 ≠ 0`](hyp:hMass). Then [The conditional binary mean score equals the arm mean minus the score argument](goal).

In notation: `conditionalScoreMean Measure.count p binaryMeanScore z a = binaryArmMean p z.2 z.1 - a`. -/
lemma binary_score_conditional_mean {X : Type*} (p : (X × Bool) × Bool → ℝ)
    (z : X × Bool) (a : ℝ) (hMass : binaryTreatmentMass p z.1 z.2 ≠ 0) :
    conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z a=binaryArmMean p z.2 z.1-a := by
  change p (z,false)+p (z,true) ≠ 0 at hMass
  have hMass' : p (z,true)+p (z,false) ≠ 0 := by simpa only [add_comm] using hMass
  simp [conditionalScoreMean,marginalDensity,integral_count,Fintype.univ_bool,binaryMeanScore,binaryArmMean]
  field_simp [hMass,hMass']
  ring

/-- Assume [nonvanishing or inequality `binaryTreatmentMass p z.1 z.2 ≠ 0`](hyp:hMass). Then [The derivative of the binary conditional mean score with respect to its regression argument is −1](goal).

The conclusion in notation is `conditionalScoreDerivative Measure.count p binaryMeanScore γ z = -1`. -/
lemma binary_score_derivative {X : Type*} (p : (X × Bool) × Bool → ℝ)
    (γ : X × Bool → ℝ) (z : X × Bool) (hMass : binaryTreatmentMass p z.1 z.2 ≠ 0) :
    conditionalScoreDerivative (Measure.count : Measure Bool) p binaryMeanScore γ z = -1 := by
  have hCurve : (fun a => conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (γ z+a))=
      (fun a => binaryArmMean p z.2 z.1-(γ z+a)) := by
    funext a
    exact binary_score_conditional_mean p z (γ z+a) hMass
  unfold conditionalScoreDerivative
  rw [hCurve]
  let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
  have hConst : HasDerivAt (fun _ : ℝ => binaryArmMean p z.2 z.1) (0 : ℝ) 0 :=
    hasDerivAt_const (0 : ℝ) _
  have hShift : HasDerivAt (fun a : ℝ => γ z+a) (0+1 : ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) (γ z)).add (hasDerivAt_id (0 : ℝ))
  have hSub : HasDerivAt (fun a : ℝ => binaryArmMean p z.2 z.1-(γ z+a)) (0-(0+1) : ℝ) 0 :=
    hConst.sub hShift
  have hD : HasDerivAt (fun a : ℝ => binaryArmMean p z.2 z.1-(γ z+a)) (-1) 0 := by
    simpa only [zero_add,zero_sub] using hSub
  exact hD.deriv

/-- [The binary mean score is affine in its nuisance argument](goal). -/
lemma binary_score_affine {Z : Type*} : Assumptions.MixedBiasAffineScore (@binaryMeanScore Z) := by
  intro o
  refine ⟨-1,(if o.2 then (1 : ℝ) else 0),?_⟩
  intro a
  unfold binaryMeanScore
  ring
end Papers.GeneralFunctional.AteApplicationComponents

namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 4000000 in
/-- Assume [positivity of `a`](hyp:ha); [nonnegativity of `C`](hyp:hC); [L2 membership under every indicated law (`∀ (t : ℝ), |t| < a → MemLp (f t) 2 μ`)](hyp:hf); [finite Lp membership (`MemLp v 2 μ`)](hyp:hv); [the quantified bounds `∀ (t : ℝ), |t| < a → ∀ᵐ (x : X) ∂μ, |f t x - f 0 x - t * v x| ≤ C * t ^ 2`](hyp:hRem). Then [A quadratic L2 remainder gives a genuine derivative of the presented function curve at zero](goal).

In notation: `HasDerivAt (fun t => presentationL2 μ (f t)) (presentationL2 μ v) 0`. -/
lemma hasDerivAt_presentation_of_quadratic_remainder {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ℝ → X → ℝ) (v : X → ℝ)
    (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, |t| < a → MemLp (f t) 2 μ) (hv : MemLp v 2 μ)
    (hRem : ∀ t : ℝ, |t| < a → ∀ᵐ x ∂μ, |f t x-f 0 x-t*v x| ≤ C*t^2) :
    HasDerivAt (fun t => presentationL2 μ (f t)) (presentationL2 μ v) 0 := by
  classical
  let g := fun t => presentationL2 μ (f t)
  let w := presentationL2 μ v
  let K : ℝ := (measureUnivNNReal μ : ℝ)^((2 : ℝ≥0∞).toReal)⁻¹
  let D : ℝ := K*C
  have hK : 0 ≤ K := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hD : 0 ≤ D := mul_nonneg hK hC
  have hCoe (t : ℝ) (ht : |t| < a) : (g t : X → ℝ) =ᵐ[μ] f t := by
    change (presentationL2 μ (f t) : X → ℝ) =ᵐ[μ] f t
    rw [presentationL2,dif_pos (hf t ht)]
    exact MemLp.coeFn_toLp _
  have hW : (w : X → ℝ) =ᵐ[μ] v := by
    change (presentationL2 μ v : X → ℝ) =ᵐ[μ] v
    rw [presentationL2,dif_pos hv]
    exact MemLp.coeFn_toLp _
  have hNorm (t : ℝ) (ht : |t| < a) : ‖g t-g 0-t • w‖ ≤ D*t^2 := by
    have hPoint : ∀ᵐ x ∂μ, ‖(g t-g 0-t • w) x‖ ≤ C*t^2 := by
      filter_upwards [Lp.coeFn_sub (g t-g 0) (t • w),Lp.coeFn_sub (g t) (g 0),
        Lp.coeFn_smul t w,hCoe t ht,hCoe 0 (by simpa using ha),hW,hRem t ht] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
      simpa only [h₁,Pi.sub_apply,h₂,h₃,Pi.smul_apply,smul_eq_mul,h₄,h₅,h₆,Real.norm_eq_abs] using h₇
    have hN := Lp.norm_le_of_ae_bound (by positivity : 0 ≤ C*t^2) hPoint
    change ‖g t-g 0-t • w‖ ≤ K*(C*t^2) at hN
    exact hN.trans_eq (by dsimp only [D];ring)
  apply HasDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := min a (ε/(D+1))
  have hδ : 0 < δ := lt_min ha (div_pos hε (by positivity))
  filter_upwards [Ioo_mem_nhds (show -δ < (0 : ℝ) by linarith) hδ] with t ht
  have htδ : |t| < δ := abs_lt.mpr ht
  have hta : |t| < a := htδ.trans_le (min_le_left _ _)
  have htD : |t| *(D+1) < ε := (lt_div_iff₀ (by positivity : 0 < D+1)).mp (htδ.trans_le (min_le_right _ _))
  change ‖g t-g 0-(t-0) • w‖ ≤ ε*‖t-0‖
  simp only [sub_zero,Real.norm_eq_abs]
  calc
    ‖g t-g 0-t • w‖ ≤ D*t^2 := hNorm t hta
    _ ≤ ε*|t| := by
      have hMul := mul_le_mul_of_nonneg_right htD.le (abs_nonneg t)
      nlinarith [sq_abs t,sq_nonneg t]
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
/-- Assume [nonvanishing `m ≠ 0`](hyp:hm); [nonvanishing `m + t * b ≠ 0`](hyp:hmt). Then [The affine-ratio first-order remainder equals the exact negative quadratic rational remainder](goal).

In notation: `(n + t * a) / (m + t * b) - n / m - t * ((a * m - n * b) / m ^ 2) = -t ^ 2 * b * (a * m - n * b) / (m ^ 2 * (m + t * b))`. -/
lemma ratio_remainder_identity (n m a b t : ℝ) (hm : m ≠ 0) (hmt : m+t*b ≠ 0) :
    (n+t*a)/(m+t*b)-n/m-t*((a*m-n*b)/m^2)=
      -t^2*b*(a*m-n*b)/(m^2*(m+t*b)) := by
  field_simp [hm,hmt]
  ring

/-- Assume [`b₀` is positive](hyp:hb₀); [`B` is positive](hyp:hB); [`b₀` is at most `m`](hyp:hm); [`|b|` is at most `B`](hyp:hb); [`|t|` is at most `b₀/(2*B)`](hyp:ht). Then [The shifted affine denominator is at least half the original lower bound `b₀`](goal). -/
lemma small_affine_denominator (m b b₀ B t : ℝ) (hb₀ : 0 < b₀) (hB : 0 < B)
    (hm : b₀ ≤ m) (hb : |b| ≤ B) (ht : |t| ≤ b₀/(2*B)) :
    b₀/2 ≤ m+t*b := by
  have hStep : |t*b| ≤ b₀/2 := by
    calc
      |t*b| = |t| *|b| := abs_mul _ _
      _ ≤ |t| *B := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
      _ ≤ (b₀/(2*B))*B := mul_le_mul_of_nonneg_right ht hB.le
      _ = b₀/2 := by field_simp
  linarith [neg_abs_le (t*b)]

/-- Assume [`b₀` is positive](hyp:hb₀); [`b₀` is at most `m`](hyp:hm); [`b₀/2` is at most `m+t*b`](hyp:hmt); [`|b|` is at most `B`](hyp:hb); [`|a*m-n*b|` is at most `A`](hyp:hNum). Then [The affine-ratio first-order Taylor remainder has absolute value at most `2 * B * A / b₀ ^ 3 * t ^ 2`](goal). -/
lemma ratio_remainder_bound (n m a b t b₀ B A : ℝ) (hb₀ : 0 < b₀)
    (hm : b₀ ≤ m) (hmt : b₀/2 ≤ m+t*b) (hb : |b| ≤ B) (hNum : |a*m-n*b| ≤ A) :
    |(n+t*a)/(m+t*b)-n/m-t*((a*m-n*b)/m^2)| ≤ (2*B*A/b₀^3)*t^2 := by
  have hmPos : 0 < m := hb₀.trans_le hm
  have hmtPos : 0 < m+t*b := (half_pos hb₀).trans_le hmt
  have hB : 0 ≤ B := (abs_nonneg b).trans hb
  have hA : 0 ≤ A := (abs_nonneg (a*m-n*b)).trans hNum
  have hDen : b₀^2*(b₀/2) ≤ m^2*(m+t*b) :=
    mul_le_mul (by nlinarith : b₀^2 ≤ m^2) hmt (by positivity) (sq_nonneg m)
  have hNumer : t^2*|b| *|a*m-n*b| ≤ t^2*B*A :=
    mul_le_mul (mul_le_mul_of_nonneg_left hb (sq_nonneg t)) hNum (abs_nonneg _) (by positivity)
  calc
    |(n+t*a)/(m+t*b)-n/m-t*((a*m-n*b)/m^2)| =
        t^2*|b| *|a*m-n*b|/(m^2*(m+t*b)) := by
      rw [ratio_remainder_identity n m a b t hmPos.ne' hmtPos.ne']
      simp only [abs_div,abs_mul,abs_neg,abs_pow,abs_of_pos hmPos,abs_of_pos hmtPos]
      rw [sq_abs]
    _ ≤ t^2*B*A/(m^2*(m+t*b)) := div_le_div_of_nonneg_right hNumer (by positivity)
    _ ≤ t^2*B*A/(b₀^2*(b₀/2)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = (2*B*A/b₀^3)*t^2 := by field_simp
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
/-- Assume [nonnegativity `0 ≤ R`](hyp:hR), and [the quantitative bound `|n| ≤ R`](hyp:hn), and [the quantitative bound `|m| ≤ R`](hyp:hm), and [the quantitative bound `|a| ≤ R`](hyp:ha), and [the quantitative bound `|b| ≤ R`](hyp:hb). Then [The numerator of the ratio derivative is bounded in absolute value by 2R²](goal).

The conclusion in notation is `|a * m - n * b| ≤ 2 * R ^ 2`. -/
lemma ratio_coefficient_bound (n m a b R : ℝ) (hR : 0 ≤ R)
    (hn : |n| ≤ R) (hm : |m| ≤ R) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |a*m-n*b| ≤ 2*R^2 := by
  have h₁ : |a*m| ≤ R*R := by
    rw [abs_mul]
    exact mul_le_mul ha hm (abs_nonneg _) hR
  have h₂ : |n*b| ≤ R*R := by
    rw [abs_mul]
    exact mul_le_mul hn hb (abs_nonneg _) hR
  calc
    |a*m-n*b| ≤ |a*m|+|n*b| := abs_sub _ _
    _ ≤ 2*R^2 := by nlinarith

/-- With [measurability of `n`](hyp:hn); [measurability of `m`](hyp:hm); [strict positivity of `b₀`](hyp:hb₀); [for almost every `x` under `μ`, the bound `b₀ ≤ m x`](hyp:hLower); [for almost every `x` under `μ`, the bound `|n x| ≤ C`](hyp:hNorm), [The conclusion gives square integrability of `(fun x => n x / m x)` under `μ`](goal). -/
lemma ratio_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n m : X → ℝ) (hn : Measurable n) (hm : Measurable m)
    (b₀ C : ℝ) (hb₀ : 0 < b₀) (hLower : ∀ᵐ x ∂μ, b₀ ≤ m x) (hNorm : ∀ᵐ x ∂μ, |n x| ≤ C) :
    MemLp (fun x => n x/m x) 2 μ := by
  apply MemLp.of_bound (hn.div hm).aestronglyMeasurable (C/b₀)
  filter_upwards [hLower,hNorm] with x hx hnC
  have hmPos : 0 < m x := hb₀.trans_le hx
  have hC : 0 ≤ C := (abs_nonneg _).trans hnC
  change |n x/m x| ≤ C/b₀
  rw [abs_div,abs_of_pos hmPos]
  exact (div_le_div_of_nonneg_right hnC hmPos.le).trans
    (div_le_div_of_nonneg_left hC hb₀ hx)
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 4000000 in
/-- Assume [measurability of `n`](hyp:hn), and [measurability of `m`](hyp:hm), and [measurability of `a`](hyp:ha), and [measurability of `b`](hyp:hb), and [positivity `0 < b₀`](hyp:hb₀), and [positivity `0 < R`](hyp:hR), and [the almost-everywhere bounds `∀ᵐ x ∂μ, b₀ ≤ m x ∧ |n x| ≤ R ∧ |m x| ≤ R ∧ |a x| ≤ R ∧ |b x| ≤ R`](hyp:hCoeff). Then [The affine ratio path in L2 has derivative given by the quotient rule at zero](goal).

The conclusion in notation is `HasDerivAt (fun t => presentationL2 μ fun x => (n x + t * a x) / (m x + t * b x)) (presentationL2 μ fun x => (a x * m x - n x * b x) / m x ^ 2) 0`. -/
lemma hasDerivAt_L2_affine_ratio {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n m a b : X → ℝ)
    (hn : Measurable n) (hm : Measurable m) (ha : Measurable a) (hb : Measurable b)
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hCoeff : ∀ᵐ x ∂μ, b₀ ≤ m x ∧ |n x| ≤ R ∧ |m x| ≤ R ∧ |a x| ≤ R ∧ |b x| ≤ R) :
    HasDerivAt (fun t => presentationL2 μ (fun x => (n x+t*a x)/(m x+t*b x)))
      (presentationL2 μ (fun x => (a x*m x-n x*b x)/(m x)^2)) 0 := by
  let δ := b₀/(2*R)
  have hδ : 0 < δ := div_pos hb₀ (by positivity)
  have hDen (t : ℝ) (ht : |t| < δ) : ∀ᵐ x ∂μ, b₀/2 ≤ m x+t*b x := by
    filter_upwards [hCoeff] with x hx
    exact small_affine_denominator (m x) (b x) b₀ R t hb₀ hR hx.1 hx.2.2.2.2 ht.le
  have hNum : ∀ᵐ x ∂μ, |a x*m x-n x*b x| ≤ 2*R^2 := by
    filter_upwards [hCoeff] with x hx
    exact ratio_coefficient_bound (n x) (m x) (a x) (b x) R hR.le hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  have hv : MemLp (fun x => (a x*m x-n x*b x)/(m x)^2) 2 μ := by
    apply ratio_memLp μ _ _ ((ha.mul hm).sub (hn.mul hb)) (hm.pow_const 2) (b₀^2) (2*R^2) (sq_pos_of_pos hb₀) ?_ hNum
    filter_upwards [hCoeff] with x hx
    nlinarith [hx.1]
  have hf (t : ℝ) (ht : |t| < δ) : MemLp (fun x => (n x+t*a x)/(m x+t*b x)) 2 μ := by
    apply ratio_memLp μ _ _ (hn.add (ha.const_mul t)) (hm.add (hb.const_mul t))
      (b₀/2) (R+|t| *R) (half_pos hb₀) (hDen t ht)
    filter_upwards [hCoeff] with x hx
    calc
      |n x+t*a x| ≤ |n x|+|t*a x| := by simpa only [Real.norm_eq_abs] using (norm_add_le (n x) (t*a x))
      _ = |n x|+|t| *|a x| := by rw [abs_mul]
      _ ≤ R+|t| *R := add_le_add hx.2.1 (mul_le_mul_of_nonneg_left hx.2.2.2.1 (abs_nonneg t))
  apply hasDerivAt_presentation_of_quadratic_remainder μ _ _ δ (2*R*(2*R^2)/b₀^3) hδ (by positivity) hf hv
  intro t ht
  filter_upwards [hCoeff,hDen t ht,hNum] with x hx hden hnum
  simpa only [zero_mul,add_zero] using
    ratio_remainder_bound (n x) (m x) (a x) (b x) t b₀ R (2*R^2) hb₀ hx.1 hden hx.2.2.2.2 hnum
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 4000000 in
/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hAnchor); [`l` is positive](hyp:hl); [`(P,Q)` belongs to `noShiftLocalModel (binaryLocalLaws μX phat r l u)`](hyp:hPQ). Then [The selected binary regression satisfies the complete score-moment condition under the candidate law](goal). -/
lemma binary_candidate_score_moment {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SigmaFinite μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hAnchor : RepresentsDensity (binaryReference μX) Phat phat)
    (r l u : ℝ) (hl : 0 < l)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (hPQ : (P,Q) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u)) :
    Definitions.ScoreMoment P (fun R => Definitions.selectedGamma binaryGammaSlice (binaryPresentation μX Phat phat R)) binaryMeanScore := by
  let p := binaryPresentation μX Phat phat P
  let g := Definitions.selectedGamma binaryGammaSlice p
  obtain ⟨hRep,_hDist,hBounds⟩ := binary_candidate_presentation μX Phat phat hAnchor r l u P hPQ.1
  have hpMeas : Measurable p := hRep.1
  have hgMeas : Measurable g := by
    change Measurable (fun z : X × Bool => p (z,true)/(p (z,false)+p (z,true)))
    fun_prop
  have hCells : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), ∀ y, l/2 ≤ p (z,y) ∧ p (z,y) ≤ 2*u :=
    (Measure.ae_ae_of_ae_prod hBounds).mono fun _ hz => Measure.ae_count_iff.mp hz
  have hRange : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), 0 ≤ g z ∧ g z ≤ 1 := by
    filter_upwards [hCells] with z hz
    have hmPos : 0 < p (z,false)+p (z,true) := by linarith [(hz false).1,(hz true).1]
    change 0 ≤ p (z,true)/(p (z,false)+p (z,true)) ∧ p (z,true)/(p (z,false)+p (z,true)) ≤ 1
    constructor
    · exact div_nonneg (by linarith [(hz true).1]) hmPos.le
    · exact (div_le_iff₀ hmPos).mpr (by linarith [(hz false).1])
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hRep
  have hAC : (trainingMarginal P : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hPull : ∀ᵐ o ∂(P : Measure ((X × Bool) × Bool)), 0 ≤ g o.1 ∧ g o.1 ≤ 1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hRange.filter_mono hAC.ae_le)
  have hYMeas : Measurable (fun y : Bool => if y then (1 : ℝ) else 0) := measurable_of_countable _
  have hFMeas : Measurable (fun o : (X × Bool) × Bool => binaryMeanScore o (g o.1)) :=
    (hYMeas.comp measurable_snd).sub (hgMeas.comp measurable_fst)
  have hInt : Integrable (fun o : (X × Bool) × Bool => binaryMeanScore o (g o.1)) (P : Measure _) := by
    apply Integrable.of_bound hFMeas.aestronglyMeasurable 1
    filter_upwards [hPull] with o ho
    have hY : 0 ≤ (if o.2 then (1 : ℝ) else 0) ∧ (if o.2 then (1 : ℝ) else 0) ≤ 1 := by
      cases o.2 <;> norm_num
    change |(if o.2 then (1 : ℝ) else 0)-g o.1| ≤ 1
    exact abs_le.mpr ⟨by linarith [hY.1,hY.2,ho.1,ho.2],by linarith [hY.1,hY.2,ho.1,ho.2]⟩
  have hRoot : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      conditionalScoreMean (Measure.count : Measure Bool) p binaryMeanScore z (g z)=0 := by
    filter_upwards [hCells] with z hz
    have hmPos : 0 < binaryTreatmentMass p z.1 z.2 := by
      change 0 < p (z,false)+p (z,true)
      linarith [(hz false).1,(hz true).1]
    rw [binary_score_conditional_mean p z (g z) hmPos.ne']
    exact sub_self _
  have hCE := GeneralUpperBiasComponents.score_condExp (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p binaryMeanScore g hRep hInt
  exact hCE.trans (ae_of_ae_map measurable_fst.aemeasurable (hRoot.filter_mono hAC.ae_le))
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
/-- With [nonvanishing of `m`](hyp:hm); [nonvanishing of `m + t * b`](hyp:hmt), [The exact identity `(A + t * B) / (m + t * b) ^ 2 - A / m ^ 2 - t * ((B * m - 2 * A * b) / m ^ 3) = t ^ 2 * b * (3 * A * m * b - 2 * B * m ^ 2 + t * (2 * A * b ^ 2 - B * m * b)) / (m ^ 3 * (m + t * b) ^ 2)` holds](goal). -/
lemma ratio_square_remainder_identity (A B m b t : ℝ) (hm : m ≠ 0) (hmt : m+t*b ≠ 0) :
    (A+t*B)/(m+t*b)^2-A/m^2-t*((B*m-2*A*b)/m^3)=
      t^2*b*(3*A*m*b-2*B*m^2+t*(2*A*b^2-B*m*b))/(m^3*(m+t*b)^2) := by
  field_simp [hm,hmt]
  ring

/-- [The two displayed formulas for the mixed derivative of a ratio agree](goal).

The conclusion in notation is `((ae * bd - ad * be) * m - 2 * (ae * m - n * be) * bd) / m ^ 3 = (2 * n * bd * be - ad * m * be - ae * m * bd) / m ^ 3`. -/
lemma mixed_ratio_derivative_identity (n m ad bd ae be : ℝ) :
    ((ae*bd-ad*be)*m-2*(ae*m-n*be)*bd)/m^3=
      (2*n*bd*be-ad*m*be-ae*m*bd)/m^3 := by
  ring

/-- With [nonnegativity of `R`](hyp:hR); [the bound `|x| ≤ R`](hyp:hx); [the bound `|y| ≤ R`](hyp:hy); [the bound `|z| ≤ R`](hyp:hz), [The bound `|x * y * z| ≤ R ^ 3` holds](goal). -/
lemma abs_triple_bound (x y z R : ℝ) (hR : 0 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
    |x*y*z| ≤ R^3 := by
  rw [abs_mul,abs_mul]
  have hxy : |x| *|y| ≤ R*R := mul_le_mul hx hy (abs_nonneg _) hR
  calc
    |x| *|y| *|z| ≤ (R*R)*R := mul_le_mul hxy hz (abs_nonneg _) (by positivity)
    _ = R^3 := by ring

/-- Assume [nonnegativity of `R`](hyp:hR); [the numerical bounds `|A| ≤ R`](hyp:hA); [the numerical bounds `|B| ≤ R`](hyp:hB); [the numerical bounds `|m| ≤ R`](hyp:hm); [the numerical bounds `|b| ≤ R`](hyp:hb); [the numerical bounds `|t| ≤ 1`](hyp:ht). Then [The absolute squared-ratio remainder coefficient is bounded by eight times the cube of the common coefficient bound](goal).

In notation: `|3 * A * m * b - 2 * B * m ^ 2 + t * (2 * A * b ^ 2 - B * m * b)| ≤ 8 * R ^ 3`. -/
lemma square_ratio_remainder_coefficient_bound (A B m b t R : ℝ) (hR : 0 ≤ R)
    (hA : |A| ≤ R) (hB : |B| ≤ R) (hm : |m| ≤ R) (hb : |b| ≤ R) (ht : |t| ≤ 1) :
    |3*A*m*b-2*B*m^2+t*(2*A*b^2-B*m*b)| ≤ 8*R^3 := by
  have hAmb := abs_triple_bound A m b R hR hA hm hb
  have hBmm := abs_triple_bound B m m R hR hB hm hm
  have hAbb := abs_triple_bound A b b R hR hA hb hb
  have hBmb := abs_triple_bound B m b R hR hB hm hb
  have h₁ : |3*A*m*b| ≤ 3*R^3 := by
    calc
      |3*A*m*b| = 3*|A*m*b| := by rw [show 3*A*m*b=3*(A*m*b) by ring,abs_mul];norm_num
      _ ≤ 3*R^3 := mul_le_mul_of_nonneg_left hAmb (by norm_num)
  have h₂ : |2*B*m^2| ≤ 2*R^3 := by
    calc
      |2*B*m^2| = 2*|B*m*m| := by rw [show 2*B*m^2=2*(B*m*m) by ring,abs_mul];norm_num
      _ ≤ 2*R^3 := mul_le_mul_of_nonneg_left hBmm (by norm_num)
  have h₃ : |2*A*b^2| ≤ 2*R^3 := by
    calc
      |2*A*b^2| = 2*|A*b*b| := by rw [show 2*A*b^2=2*(A*b*b) by ring,abs_mul];norm_num
      _ ≤ 2*R^3 := mul_le_mul_of_nonneg_left hAbb (by norm_num)
  have hInside : |2*A*b^2-B*m*b| ≤ 3*R^3 :=
    (abs_sub _ _).trans (by linarith)
  have hTerm : |t*(2*A*b^2-B*m*b)| ≤ 3*R^3 := by
    rw [abs_mul]
    exact (mul_le_mul ht hInside (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  calc
    |3*A*m*b-2*B*m^2+t*(2*A*b^2-B*m*b)| ≤
      |3*A*m*b-2*B*m^2|+|t*(2*A*b^2-B*m*b)| := abs_add_le _ _
    _ ≤ 8*R^3 := by linarith [abs_sub (3*A*m*b) (2*B*m^2)]

/-- Assume [positivity `0 < b₀`](hyp:hb₀), and [the quantitative bound `b₀ ≤ m`](hyp:hm), and [the quantitative bound `b₀/2 ≤ m+t*b`](hyp:hmt), and [the quantitative bound `|b| ≤ D`](hyp:hb), and [the quantitative bound `|3*A*m*b-2*B*m^2+t*(2*A*b^2-B*m*b)| ≤ H`](hyp:hNum). Then [The displayed square-denominator ratio remainder is bounded by (4DH/b₀⁵)t²](goal).

The conclusion in notation is `|(A + t * B) / (m + t * b) ^ 2 - A / m ^ 2 - t * ((B * m - 2 * A * b) / m ^ 3)| ≤ 4 * D * H / b₀ ^ 5 * t ^ 2`. -/
lemma ratio_square_remainder_bound (A B m b t b₀ D H : ℝ) (hb₀ : 0 < b₀)
    (hm : b₀ ≤ m) (hmt : b₀/2 ≤ m+t*b) (hb : |b| ≤ D)
    (hNum : |3*A*m*b-2*B*m^2+t*(2*A*b^2-B*m*b)| ≤ H) :
    |(A+t*B)/(m+t*b)^2-A/m^2-t*((B*m-2*A*b)/m^3)| ≤ (4*D*H/b₀^5)*t^2 := by
  have hmPos : 0 < m := hb₀.trans_le hm
  have hmtPos : 0 < m+t*b := (half_pos hb₀).trans_le hmt
  have hD : 0 ≤ D := (abs_nonneg b).trans hb
  have hH : 0 ≤ H := (abs_nonneg _).trans hNum
  have hMCube : b₀^3 ≤ m^3 := by gcongr
  have hDenSq : (b₀/2)^2 ≤ (m+t*b)^2 := by gcongr
  have hDen : b₀^3*(b₀/2)^2 ≤ m^3*(m+t*b)^2 :=
    mul_le_mul hMCube hDenSq (sq_nonneg _) (by positivity)
  have hNumer : t^2*|b| *|3*A*m*b-2*B*m^2+t*(2*A*b^2-B*m*b)| ≤ t^2*D*H :=
    mul_le_mul (mul_le_mul_of_nonneg_left hb (sq_nonneg t)) hNum (abs_nonneg _) (by positivity)
  calc
    |(A+t*B)/(m+t*b)^2-A/m^2-t*((B*m-2*A*b)/m^3)| =
        t^2*|b| *|3*A*m*b-2*B*m^2+t*(2*A*b^2-B*m*b)|/(m^3*(m+t*b)^2) := by
      rw [ratio_square_remainder_identity A B m b t hmPos.ne' hmtPos.ne']
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hmPos,abs_of_pos hmtPos]
      rw [sq_abs]
    _ ≤ t^2*D*H/(m^3*(m+t*b)^2) := div_le_div_of_nonneg_right hNumer (by positivity)
    _ ≤ t^2*D*H/(b₀^3*(b₀/2)^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = (4*D*H/b₀^5)*t^2 := by
      field_simp
      norm_num
end Papers.GeneralFunctional.AteApplicationComponents

namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 4000000 in
/-- Assume [measurability (`Measurable A`)](hyp:hA); [measurability (`Measurable m`)](hyp:hm); [measurability (`Measurable B`)](hyp:hB); [measurability (`Measurable b`)](hyp:hb); [positivity of `b₀`](hyp:hb₀); [positivity of `R`](hyp:hR); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, b₀ ≤ m x ∧ |A x| ≤ R ∧ |m x| ≤ R ∧ |B x| ≤ R ∧ |b x| ≤ R`](hyp:hCoeff). Then [The L2 curve given by an affine numerator over a squared affine denominator has the quotient-rule derivative at zero](goal).

In notation: `HasDerivAt (fun t => presentationL2 μ fun x => (A x + t * B x) / (m x + t * b x) ^ 2) (presentationL2 μ fun x => (B x * m x - 2 * A x * b x) / m x ^ 3) 0`. -/
lemma hasDerivAt_L2_affine_over_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A m B b : X → ℝ)
    (hA : Measurable A) (hm : Measurable m) (hB : Measurable B) (hb : Measurable b)
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hCoeff : ∀ᵐ x ∂μ, b₀ ≤ m x ∧ |A x| ≤ R ∧ |m x| ≤ R ∧ |B x| ≤ R ∧ |b x| ≤ R) :
    HasDerivAt (fun t => presentationL2 μ (fun x => (A x+t*B x)/(m x+t*b x)^2))
      (presentationL2 μ (fun x => (B x*m x-2*A x*b x)/(m x)^3)) 0 := by
  let δ := min 1 (b₀/(2*R))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hb₀ (by positivity))
  have hDen (t : ℝ) (ht : |t| < δ) : ∀ᵐ x ∂μ, b₀/2 ≤ m x+t*b x := by
    filter_upwards [hCoeff] with x hx
    exact small_affine_denominator (m x) (b x) b₀ R t hb₀ hR hx.1 hx.2.2.2.2
      (ht.le.trans (min_le_right _ _))
  have hNum : ∀ᵐ x ∂μ, |B x*m x-2*A x*b x| ≤ 2*(2*R)^2 := by
    filter_upwards [hCoeff] with x hx
    have h2A : |2*A x| ≤ 2*R := by
      rw [abs_mul]
      norm_num
      linarith [hx.2.1]
    exact ratio_coefficient_bound (2*A x) (m x) (B x) (b x) (2*R) (by positivity)
      h2A (by linarith [hx.2.2.1]) (by linarith [hx.2.2.2.1]) (by linarith [hx.2.2.2.2])
  have hv : MemLp (fun x => (B x*m x-2*A x*b x)/(m x)^3) 2 μ := by
    apply ratio_memLp μ _ _ ((hB.mul hm).sub ((hA.const_mul 2).mul hb)) (hm.pow_const 3)
      (b₀^3) (2*(2*R)^2) (by positivity) ?_ hNum
    filter_upwards [hCoeff] with x hx
    exact pow_le_pow_left₀ hb₀.le hx.1 3
  have hf (t : ℝ) (ht : |t| < δ) : MemLp (fun x => (A x+t*B x)/(m x+t*b x)^2) 2 μ := by
    apply ratio_memLp μ _ _ (hA.add (hB.const_mul t)) ((hm.add (hb.const_mul t)).pow_const 2)
      ((b₀/2)^2) (R+|t| *R) (by positivity) ?_ ?_
    · filter_upwards [hDen t ht] with x hx
      exact pow_le_pow_left₀ (by positivity : 0 ≤ b₀/2) hx 2
    · filter_upwards [hCoeff] with x hx
      calc
        |A x+t*B x| ≤ |A x|+|t*B x| := abs_add_le _ _
        _ = |A x|+|t| *|B x| := by rw [abs_mul]
        _ ≤ R+|t| *R := add_le_add hx.2.1 (mul_le_mul_of_nonneg_left hx.2.2.2.1 (abs_nonneg t))
  apply hasDerivAt_presentation_of_quadratic_remainder μ _ _ δ (4*R*(8*R^3)/b₀^5) hδ (by positivity) hf hv
  intro t ht
  filter_upwards [hCoeff,hDen t ht] with x hx hden
  have hnum := square_ratio_remainder_coefficient_bound (A x) (B x) (m x) (b x) t R hR.le
    hx.2.1 hx.2.2.2.1 hx.2.2.1 hx.2.2.2.2 (ht.le.trans (min_le_left _ _))
  simpa only [zero_mul,add_zero] using
    ratio_square_remainder_bound (A x) (B x) (m x) (b x) t b₀ R (8*R^3) hb₀ hx.1 hden hx.2.2.2.2 hnum
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [`n` is measurable](hyp:hn); [`m` is measurable](hyp:hm); [`ad` is measurable](hyp:had); [`bd` is measurable](hyp:hbd); [`ae` is measurable](hyp:hae); [`be` is measurable](hyp:hbe); [`b₀` is positive](hyp:hb₀); [`R` is positive](hyp:hR); [for almost every `x ∂μ`, `b₀` is at most `m x` and `|n x|` is at most `R` and `|m x|` is at most `R` and `|ad x|` is at most `R` and `|bd x|` is at most `R` and `|ae x|` is at most `R` and `|be x|` is at most `R`](hyp:hCoeff). Then [The mixed derivative at zero of the L2 class of the two-parameter affine ratio is the L2 class of its cubic-denominator mixed ratio coefficient](goal). -/
lemma hasDerivAt_L2_mixed_affine_ratio {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n m ad bd ae be : X → ℝ)
    (hn : Measurable n) (hm : Measurable m) (had : Measurable ad) (hbd : Measurable bd)
    (hae : Measurable ae) (hbe : Measurable be)
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hCoeff : ∀ᵐ x ∂μ, b₀ ≤ m x ∧ |n x| ≤ R ∧ |m x| ≤ R ∧ |ad x| ≤ R ∧ |bd x| ≤ R ∧ |ae x| ≤ R ∧ |be x| ≤ R) :
    HasDerivAt (fun s => deriv (fun t => presentationL2 μ
        (fun x => (n x+s*ad x+t*ae x)/(m x+s*bd x+t*be x))) 0)
      (presentationL2 μ (fun x => (2*n x*bd x*be x-ad x*m x*be x-ae x*m x*bd x)/(m x)^3)) 0 := by
  let U := fun x => ae x*m x-n x*be x
  let V := fun x => ae x*bd x-ad x*be x
  let S := 1+R+2*R^2
  have hS : 0 < S := by dsimp only [S];positivity
  have hRS : R ≤ S := by dsimp only [S];nlinarith [sq_nonneg R]
  have hQS : 2*R^2 ≤ S := by dsimp only [S];linarith
  have hUV : ∀ᵐ x ∂μ, b₀ ≤ m x ∧ |U x| ≤ S ∧ |m x| ≤ S ∧ |V x| ≤ S ∧ |bd x| ≤ S := by
    filter_upwards [hCoeff] with x hx
    obtain ⟨hm0,hnR,hmR,hadR,hbdR,haeR,hbeR⟩ := hx
    have hU := ratio_coefficient_bound (n x) (m x) (ae x) (be x) R hR.le hnR hmR haeR hbeR
    have hV := ratio_coefficient_bound (ad x) (bd x) (ae x) (be x) R hR.le hadR hbdR haeR hbeR
    exact ⟨hm0,hU.trans hQS,hmR.trans hRS,hV.trans hQS,hbdR.trans hRS⟩
  have hSquare := hasDerivAt_L2_affine_over_square μ U m V bd
    ((hae.mul hm).sub (hn.mul hbe)) hm ((hae.mul hbd).sub (had.mul hbe)) hbd b₀ S hb₀ hS hUV
  have hVec : (fun x => (V x*m x-2*U x*bd x)/(m x)^3)=
      (fun x => (2*n x*bd x*be x-ad x*m x*be x-ae x*m x*bd x)/(m x)^3) := by
    funext x
    exact mixed_ratio_derivative_identity (n x) (m x) (ad x) (bd x) (ae x) (be x)
  rw [hVec] at hSquare
  apply hSquare.congr_of_eventuallyEq
  let δ := min 1 (b₀/(2*R))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hb₀ (by positivity))
  filter_upwards [Ioo_mem_nhds (show -δ < (0 : ℝ) by linarith) hδ] with s hs
  have hsAbs : |s| < δ := abs_lt.mpr hs
  have hsOne : |s| ≤ 1 := hsAbs.le.trans (min_le_left _ _)
  have hsCap : |s| ≤ b₀/(2*R) := hsAbs.le.trans (min_le_right _ _)
  have hBound (v w : ℝ) (hv : |v| ≤ R) (hw : |w| ≤ R) : |v+s*w| ≤ 2*R := by
    calc
      |v+s*w| ≤ |v|+|s*w| := abs_add_le _ _
      _ = |v|+|s| *|w| := by rw [abs_mul]
      _ ≤ R+1*R := add_le_add hv (mul_le_mul hsOne hw (abs_nonneg _) zero_le_one)
      _ = 2*R := by ring
  have hShift : ∀ᵐ x ∂μ, b₀/2 ≤ m x+s*bd x ∧ |n x+s*ad x| ≤ 2*R ∧
      |m x+s*bd x| ≤ 2*R ∧ |ae x| ≤ 2*R ∧ |be x| ≤ 2*R := by
    filter_upwards [hCoeff] with x hx
    obtain ⟨hm0,hnR,hmR,hadR,hbdR,haeR,hbeR⟩ := hx
    exact ⟨small_affine_denominator (m x) (bd x) b₀ R s hb₀ hR hm0 hbdR hsCap,
      hBound _ _ hnR hadR,hBound _ _ hmR hbdR,by linarith,by linarith⟩
  have hInner := hasDerivAt_L2_affine_ratio μ (fun x => n x+s*ad x) (fun x => m x+s*bd x) ae be
    (hn.add (had.const_mul s)) (hm.add (hbd.const_mul s)) hae hbe (b₀/2) (2*R) (half_pos hb₀) (by positivity) hShift
  have hFormula : (fun x => (ae x*(m x+s*bd x)-(n x+s*ad x)*be x)/(m x+s*bd x)^2)=
      (fun x => (U x+s*V x)/(m x+s*bd x)^2) := by
    funext x
    congr 1
    dsimp only [U,V]
    ring
  exact hInner.deriv.trans (congrArg (presentationL2 μ) hFormula)
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
/-- Assume [`n` is measurable](hyp:hn); [`m` is measurable](hyp:hm); [`a` is measurable](hyp:ha); [`b` is measurable](hyp:hb); [`b₀` is positive](hyp:hb₀); [`R` is positive](hyp:hR); [for almost every `x ∂μ`, `b₀` is at most `m x` and `|n x|` is at most `R` and `|m x|` is at most `R` and `|a x|` is at most `R` and `|b x|` is at most `R`](hyp:hCoeff). Then [The affine ratio belongs to L2 throughout some positive two-sided neighborhood of time zero](goal). -/
lemma affine_ratio_local_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n m a b : X → ℝ)
    (hn : Measurable n) (hm : Measurable m) (ha : Measurable a) (hb : Measurable b)
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hCoeff : ∀ᵐ x ∂μ, b₀ ≤ m x ∧ |n x| ≤ R ∧ |m x| ≤ R ∧ |a x| ≤ R ∧ |b x| ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → MemLp (fun x => (n x+t*a x)/(m x+t*b x)) 2 μ := by
  refine ⟨b₀/(2*R),by positivity,?_⟩
  intro t ht
  apply ratio_memLp μ _ _ (hn.add (ha.const_mul t)) (hm.add (hb.const_mul t))
    (b₀/2) (R+|t| *R) (half_pos hb₀) ?_ ?_
  · filter_upwards [hCoeff] with x hx
    exact small_affine_denominator (m x) (b x) b₀ R t hb₀ hR hx.1 hx.2.2.2.2 ht.le
  · filter_upwards [hCoeff] with x hx
    calc
      |n x+t*a x| ≤ |n x|+|t*a x| := abs_add_le _ _
      _ = |n x|+|t| *|a x| := by rw [abs_mul]
      _ ≤ R+|t| *R := add_le_add hx.2.1 (mul_le_mul_of_nonneg_left hx.2.2.2.1 (abs_nonneg t))

/-- With [measurability of `n`](hyp:hn); [measurability of `m`](hyp:hm); [measurability of `a`](hyp:ha); [measurability of `b`](hyp:hb); [strict positivity of `b₀`](hyp:hb₀); [strict positivity of `R`](hyp:hR); [for almost every `x` under `μ`, the bound `b₀ ≤ m x + τ * b x` and the bound `|n x + τ * a x| ≤ R` and the bound `|m x + τ * b x| ≤ R` and the bound `|a x| ≤ R` and the bound `|b x| ≤ R`](hyp:hCoeff), [The conclusion gives `(fun t => presentationL2 μ fun x => (n x + t * a x) / (m x + t * b x))` having derivative `(presentationL2 μ fun x => (a x * (m x + τ * b x) - (n x + τ * a x) * b x) / (m x + τ * b x) ^ 2)` at `τ`](goal). -/
lemma hasDerivAt_L2_affine_ratio_at {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n m a b : X → ℝ)
    (hn : Measurable n) (hm : Measurable m) (ha : Measurable a) (hb : Measurable b)
    (τ b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hCoeff : ∀ᵐ x ∂μ, b₀ ≤ m x+τ*b x ∧ |n x+τ*a x| ≤ R ∧ |m x+τ*b x| ≤ R ∧ |a x| ≤ R ∧ |b x| ≤ R) :
    HasDerivAt (fun t => presentationL2 μ (fun x => (n x+t*a x)/(m x+t*b x)))
      (presentationL2 μ (fun x => (a x*(m x+τ*b x)-(n x+τ*a x)*b x)/(m x+τ*b x)^2)) τ := by
  have hShift := hasDerivAt_L2_affine_ratio μ (fun x => n x+τ*a x) (fun x => m x+τ*b x) a b
    (hn.add (ha.const_mul τ)) (hm.add (hb.const_mul τ)) ha hb b₀ R hb₀ hR hCoeff
  have h := hShift.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  simp only [Function.comp_def,Function.id_def,one_smul] at h
  have hCurve : (fun t => presentationL2 μ (fun x => (n x+τ*a x+(t-τ)*a x)/(m x+τ*b x+(t-τ)*b x)))=
      (fun t => presentationL2 μ (fun x => (n x+t*a x)/(m x+t*b x))) := by
    funext t
    congr 1
    funext x
    congr 1 <;> ring
  rwa [hCurve] at h
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd). Then [The binary numerator and marginal, and their direction coefficients, are measurable and have a common positive finite almost-everywhere absolute bound, while the base marginal is at least `l`](goal). -/
lemma binary_rawGamma_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    ∃ R : ℝ, 0 < R ∧
      Measurable (fun z : X × Bool => p (z,true)) ∧
      Measurable (fun z : X × Bool => p (z,false)+p (z,true)) ∧
      Measurable (fun z : X × Bool => d.1 (z,true)) ∧
      Measurable (fun z : X × Bool => d.1 (z,false)+d.1 (z,true)) ∧
      ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
        l ≤ p (z,false)+p (z,true) ∧ |p (z,true)| ≤ R ∧ |p (z,false)+p (z,true)| ≤ R ∧
          |d.1 (z,true)| ≤ R ∧ |d.1 (z,false)+d.1 (z,true)| ≤ R := by
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hDir := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) d.1 N hN hNorm.1
  have hDirZ := (Measure.ae_ae_of_ae_prod hDir).mono fun _ hz => Measure.ae_count_iff.mp hz
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAd.2.2.2
  let n := fun z : X × Bool => p (z,true)
  let m := fun z : X × Bool => p (z,false)+p (z,true)
  let a := fun z : X × Bool => d.1 (z,true)
  let b := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
  let R := 1+4*|u|+2*N
  have hR : 0 < R := by dsimp only [R];linarith [abs_nonneg u]
  have hBase : Measurable p := hAd.2.1.1
  have hStep : Measurable d.1 := hd.1
  have hn : Measurable n := hBase.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable m := (hBase.comp (measurable_id.prodMk measurable_const)).add
    (hBase.comp (measurable_id.prodMk measurable_const))
  have ha : Measurable a := hStep.comp (measurable_id.prodMk measurable_const)
  have hb : Measurable b := (hStep.comp (measurable_id.prodMk measurable_const)).add
    (hStep.comp (measurable_id.prodMk measurable_const))
  have hCoeff : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      l ≤ m z ∧ |n z| ≤ R ∧ |m z| ≤ R ∧ |a z| ≤ R ∧ |b z| ≤ R := by
    filter_upwards [hSlices,hDirZ] with z hz hdz
    have hf := hz.1 (z.2,false)
    have ht := hz.1 (z.2,true)
    change l/2 ≤ p (z,false) ∧ p (z,false) ≤ 2*u at hf
    change l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u at ht
    have hn0 : 0 ≤ n z := by dsimp only [n];linarith [ht.1]
    have hm0 : 0 ≤ m z := by dsimp only [m];linarith [hf.1,ht.1]
    have hbAbs : |b z| ≤ 2*N := (abs_add_le _ _).trans (by linarith [hdz false,hdz true])
    refine ⟨?_,?_,?_,?_,?_⟩
    · dsimp only [m];linarith [hf.1,ht.1]
    · rw [abs_of_nonneg hn0]
      dsimp only [n,R]
      linarith [ht.2,le_abs_self u]
    · rw [abs_of_nonneg hm0]
      dsimp only [m,R]
      linarith [hf.2,ht.2,le_abs_self u]
    · exact (hdz true).trans (by dsimp only [R];linarith [abs_nonneg u])
    · exact hbAbs.trans (by dsimp only [R];linarith [abs_nonneg u])
  exact ⟨R,hR,hn,hm,ha,hb,hCoeff⟩

/-- [The binary regression along an affine density path equals the perturbed true-response cell divided by the perturbed arm mass](goal).

In notation: `rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) = fun z => (p (z, true) + t * d.1 (z, true)) / (p (z, false) + p (z, true) + t * (d.1 (z, false) + d.1 (z, true)))`. -/
lemma binary_rawGamma_curve {X : Type*} (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (d : RawDirection (X × Bool) Bool) (t : ℝ) :
    rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)=
      (fun z => (p (z,true)+t*d.1 (z,true))/((p (z,false)+p (z,true))+t*(d.1 (z,false)+d.1 (z,true)))) := by
  funext z
  change (p (z,true)+t*d.1 (z,true))/((p (z,false)+t*d.1 (z,false))+(p (z,true)+t*d.1 (z,true)))=_
  congr 1; ring

set_option maxHeartbeats 8000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd). Then [The binary raw regression along an affine density path has the displayed first L2 derivative at zero](goal).

The conclusion in notation is `HasDerivAt (fun t => presentationL2 (μX.prod Measure.count) (rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) (presentationL2 (μX.prod Measure.count) fun z => (d.1 (z, true) * (p (z, false) + p (z, true)) - p (z, true) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 2) 0`. -/
lemma binary_rawGamma_first {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    HasDerivAt (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
      (rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z =>
        (d.1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*(d.1 (z,false)+d.1 (z,true)))/
          (p (z,false)+p (z,true))^2)) 0  := by
  obtain ⟨R,hR,hn,hm,ha,hb,hCoeff⟩ := binary_rawGamma_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hCurve : (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
      (rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))=
      (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z =>
        (p (z,true)+t*d.1 (z,true))/((p (z,false)+p (z,true))+t*(d.1 (z,false)+d.1 (z,true))))) := by
    funext t
    exact congrArg (presentationL2 (μX.prod (Measure.count : Measure Bool))) (binary_rawGamma_curve p q d t)
  rw [hCurve]
  exact hasDerivAt_L2_affine_ratio (μX.prod (Measure.count : Measure Bool)) _ _ _ _ hn hm ha hb l R hl hR hCoeff

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd). Then [The raw binary regression on the affine path belongs to reference L2 throughout some positive two-sided time neighborhood](goal). -/
lemma binary_rawGamma_local_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      MemLp (rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
        2 (μX.prod (Measure.count : Measure Bool)) := by
  obtain ⟨R,hR,hn,hm,ha,hb,hCoeff⟩ := binary_rawGamma_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  obtain ⟨δ,hδ,hMem⟩ := affine_ratio_local_memLp (μX.prod (Measure.count : Measure Bool)) _ _ _ _ hn hm ha hb l R hl hR hCoeff
  refine ⟨δ,hδ,?_⟩
  intro t ht
  rw [binary_rawGamma_curve]
  exact hMem t ht

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd), [The binary regression along the affine density path belongs to reference L2 throughout some positive two-sided time neighborhood, and its L2 presentation curve has the designated first nuisance derivative at zero.](goal). -/
lemma binary_rawGamma_first_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      MemLp (rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
        2 (μX.prod (Measure.count : Measure Bool))) ∧
    HasDerivAt (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
      (rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d) 0 := by
  have hD := binary_rawGamma_first μX l u hl model P Q p q hAd normG normK hG hK d hd
  exact ⟨binary_rawGamma_local_memLp μX l u hl model P Q p q hAd normG normK hG hK d hd,hD.differentiableAt.hasDerivAt⟩
end Papers.GeneralFunctional.AteApplicationComponents

namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [measurability (`Measurable n`)](hyp:hn); [measurability (`Measurable m`)](hyp:hm); [measurability (`Measurable ad`)](hyp:had); [measurability (`Measurable bd`)](hyp:hbd); [measurability (`Measurable ae`)](hyp:hae); [measurability (`Measurable be`)](hyp:hbe); [positivity of `b₀`](hyp:hb₀); [positivity of `R`](hyp:hR); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, b₀ ≤ m x ∧ |n x| ≤ R ∧ |m x| ≤ R ∧ |ad x| ≤ R ∧ |bd x| ≤ R ∧ |ae x| ≤ R ∧ |be x| ≤ R`](hyp:hCoeff). Then [There is a positive parameter rectangle on which the affine ratio belongs to L2 and its L2 curve has a genuine derivative in the second parameter](goal).

In notation: `∃ a b, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ), |s| < a → |t| < b → MemLp (fun x => (n x + s * ad x + t * ae x) / (m x + s * bd x + t * be x)) 2 μ ∧ HasDerivAt (fun v => presentationL2 μ fun x => (n x + s * ad x + v * ae x) / (m x + s * bd x + v * be x)) (deriv (fun v => presentationL2 μ fun x => (n x + s * ad x + v * ae x) / (m x + s * bd x + v * be x)) t) t`. -/
lemma affine_ratio_rectangle_regular {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n m ad bd ae be : X → ℝ)
    (hn : Measurable n) (hm : Measurable m) (had : Measurable ad) (hbd : Measurable bd)
    (hae : Measurable ae) (hbe : Measurable be)
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hCoeff : ∀ᵐ x ∂μ, b₀ ≤ m x ∧ |n x| ≤ R ∧ |m x| ≤ R ∧ |ad x| ≤ R ∧ |bd x| ≤ R ∧ |ae x| ≤ R ∧ |be x| ≤ R) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (fun x => (n x+s*ad x+t*ae x)/(m x+s*bd x+t*be x)) 2 μ ∧
      HasDerivAt (fun v => presentationL2 μ (fun x => (n x+s*ad x+v*ae x)/(m x+s*bd x+v*be x)))
        (deriv (fun v => presentationL2 μ (fun x => (n x+s*ad x+v*ae x)/(m x+s*bd x+v*be x))) t) t := by
  let δ := min 1 (b₀/(4*R))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hb₀ (by positivity))
  refine ⟨δ,δ,hδ,hδ,?_⟩
  intro s t hs ht
  have hsOne : |s| ≤ 1 := hs.le.trans (min_le_left _ _)
  have htOne : |t| ≤ 1 := ht.le.trans (min_le_left _ _)
  have hsCap : |s| ≤ b₀/(4*R) := hs.le.trans (min_le_right _ _)
  have htCap : |t| ≤ b₀/(4*R) := ht.le.trans (min_le_right _ _)
  have hStep (v w : ℝ) (hv : |v| ≤ b₀/(4*R)) (hw : |w| ≤ R) : |v*w| ≤ b₀/4 := by
    calc
      |v*w| = |v| *|w| := abs_mul _ _
      _ ≤ (b₀/(4*R))*R := mul_le_mul hv hw (abs_nonneg _) (by positivity)
      _ = b₀/4 := by field_simp
  have hAbs (v w z : ℝ) (hv : |v| ≤ R) (hw : |w| ≤ R) (hz : |z| ≤ R) : |v+s*w+t*z| ≤ 3*R := by
    calc
      |v+s*w+t*z| ≤ |v+s*w|+|t*z| := abs_add_le _ _
      _ ≤ |v|+|s*w|+|t*z| := add_le_add (abs_add_le _ _) le_rfl
      _ = |v|+|s| *|w|+|t| *|z| := by rw [abs_mul,abs_mul]
      _ ≤ R+1*R+1*R := add_le_add (add_le_add hv (mul_le_mul hsOne hw (abs_nonneg _) zero_le_one))
        (mul_le_mul htOne hz (abs_nonneg _) zero_le_one)
      _ = 3*R := by ring
  have hShift : ∀ᵐ x ∂μ, b₀/2 ≤ m x+s*bd x+t*be x ∧ |n x+s*ad x+t*ae x| ≤ 3*R ∧
      |m x+s*bd x+t*be x| ≤ 3*R ∧ |ae x| ≤ 3*R ∧ |be x| ≤ 3*R := by
    filter_upwards [hCoeff] with x hx
    obtain ⟨hm0,hnR,hmR,hadR,hbdR,haeR,hbeR⟩ := hx
    have hsB := hStep s (bd x) hsCap hbdR
    have htB := hStep t (be x) htCap hbeR
    refine ⟨?_,hAbs _ _ _ hnR hadR haeR,hAbs _ _ _ hmR hbdR hbeR,by linarith,by linarith⟩
    linarith [neg_abs_le (s*bd x),neg_abs_le (t*be x)]
  have hMem := ratio_memLp μ (fun x => n x+s*ad x+t*ae x) (fun x => m x+s*bd x+t*be x)
    ((hn.add (had.const_mul s)).add (hae.const_mul t)) ((hm.add (hbd.const_mul s)).add (hbe.const_mul t))
    (b₀/2) (3*R) (half_pos hb₀) (hShift.mono fun _ hx => hx.1) (hShift.mono fun _ hx => hx.2.1)
  have hInner := hasDerivAt_L2_affine_ratio_at μ (fun x => n x+s*ad x) (fun x => m x+s*bd x) ae be
    (hn.add (had.const_mul s)) (hm.add (hbd.const_mul s)) hae hbe t (b₀/2) (3*R) (half_pos hb₀) (by positivity) hShift
  exact ⟨hMem,hInner.differentiableAt.hasDerivAt⟩
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
/-- [The two-parameter binary raw regression is the perturbed positive-outcome cell density divided by the sum of the two perturbed outcome-cell densities at the current treatment](goal).

The conclusion in notation is `rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) = fun z => (p (z, true) + s * d.1 (z, true) + t * e.1 (z, true)) / (p (z, false) + p (z, true) + s * (d.1 (z, false) + d.1 (z, true)) + t * (e.1 (z, false) + e.1 (z, true)))`. -/
lemma binary_rawGamma_two_parameter_curve {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool) (s t : ℝ) :
    rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)=
      (fun z => (p (z,true)+s*d.1 (z,true)+t*e.1 (z,true))/
        ((p (z,false)+p (z,true))+s*(d.1 (z,false)+d.1 (z,true))+t*(e.1 (z,false)+e.1 (z,true)))) := by
  funext z
  change (p (z,true)+s*d.1 (z,true)+t*e.1 (z,true))/
    ((p (z,false)+s*d.1 (z,false)+t*e.1 (z,false))+(p (z,true)+s*d.1 (z,true)+t*e.1 (z,true)))=_
  congr 1
  ring

set_option maxHeartbeats 8000000 in
/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he). Then [The binary regression has a positive L2 differentiability rectangle and the mixed derivative equals the rational coefficient divided by the cubed arm mass](goal). -/
lemma binary_rawGamma_mixed {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    let n := fun z : X × Bool => p (z,true)
    let m := fun z : X × Bool => p (z,false)+p (z,true)
    let ad := fun z : X × Bool => d.1 (z,true)
    let bd := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
    let ae := fun z : X × Bool => e.1 (z,true)
    let be := fun z : X × Bool => e.1 (z,false)+e.1 (z,true)
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod (Measure.count : Measure Bool)) ∧
      HasDerivAt (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
        (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice)
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z =>
        (2*n z*bd z*be z-ad z*m z*be z-ae z*m z*bd z)/(m z)^3)) 0 := by
  dsimp only
  obtain ⟨Rd,hRd,hn,hm,had,hbd,hCd⟩ := binary_rawGamma_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  obtain ⟨Re,hRe,_hn,_hm,hae,hbe,hCe⟩ := binary_rawGamma_coefficients μX l u hl model P Q p q hAd normG normK hG hK e he
  let n := fun z : X × Bool => p (z,true)
  let m := fun z : X × Bool => p (z,false)+p (z,true)
  let ad := fun z : X × Bool => d.1 (z,true)
  let bd := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
  let ae := fun z : X × Bool => e.1 (z,true)
  let be := fun z : X × Bool => e.1 (z,false)+e.1 (z,true)
  let R := Rd+Re
  have hR : 0 < R := add_pos hRd hRe
  have hCoeff : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      l ≤ m z ∧ |n z| ≤ R ∧ |m z| ≤ R ∧ |ad z| ≤ R ∧ |bd z| ≤ R ∧ |ae z| ≤ R ∧ |be z| ≤ R := by
    filter_upwards [hCd,hCe] with z hz hez
    obtain ⟨hl0,hnR,hmR,hadR,hbdR⟩ := hz
    obtain ⟨_hl0,_hnR,_hmR,haeR,hbeR⟩ := hez
    exact ⟨hl0,hnR.trans (by dsimp only [R];linarith),hmR.trans (by dsimp only [R];linarith),
      hadR.trans (by dsimp only [R];linarith),hbdR.trans (by dsimp only [R];linarith),
      haeR.trans (by dsimp only [R];linarith),hbeR.trans (by dsimp only [R];linarith)⟩
  have hCurve (s t : ℝ) : rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t)=
      (fun z => (n z+s*ad z+t*ae z)/(m z+s*bd z+t*be z)) :=
    binary_rawGamma_two_parameter_curve p q d e s t
  obtain ⟨a,b,ha,hb,hRect⟩ := affine_ratio_rectangle_regular (μX.prod (Measure.count : Measure Bool))
    n m ad bd ae be hn hm had hbd hae hbe l R hl hR hCoeff
  refine ⟨⟨a,b,ha,hb,?_⟩,?_⟩
  · intro s t hs ht
    constructor
    · rw [hCurve s t]
      exact (hRect s t hs ht).1
    · have hFn : (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))=
          (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z => (n z+s*ad z+v*ae z)/(m z+s*bd z+v*be z))) := by
        funext v
        exact congrArg (presentationL2 (μX.prod (Measure.count : Measure Bool))) (hCurve s v)
      simpa only [hFn] using (hRect s t hs ht).2
  · have hOuter : (fun s => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice)
          (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)=
          (fun s => deriv (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
            (fun z => (n z+s*ad z+t*ae z)/(m z+s*bd z+t*be z))) 0) := by
        funext s
        change deriv (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t))) 0=_
        congr 1
        funext t
        exact congrArg (presentationL2 (μX.prod (Measure.count : Measure Bool))) (hCurve s t)
    rw [hOuter]
    exact hasDerivAt_L2_mixed_affine_ratio (μX.prod (Measure.count : Measure Bool)) n m ad bd ae be
      hn hm had hbd hae hbe l R hl hR hCoeff

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK e`)](hyp:he). Then [The binary regression has square-integrable values on a positive two-parameter neighborhood and the specified continuous first and mixed L2 derivatives there](goal).

The conclusion in notation is `(∃ a b, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ), |s| < a → |t| < b → MemLp (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod Measure.count) ∧ HasDerivAt (fun v => presentationL2 (μX.prod Measure.count) (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) (deriv (fun v => presentationL2 (μX.prod Measure.count) (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧ HasDerivAt (fun s => nuisanceFirst (μX.prod Measure.count) (rawGamma binaryGammaSlice) (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e) (nuisanceSecond (μX.prod Measure.count) (rawGamma binaryGammaSlice) p q d e) 0`. -/
lemma binary_rawGamma_mixed_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod (Measure.count : Measure Bool)) ∧
      HasDerivAt (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
        (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice)
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e) 0 := by
  obtain ⟨hRect,hD⟩ := binary_rawGamma_mixed μX l u hl model P Q p q hAd normG normK hG hK d hd e he
  exact ⟨hRect,hD.differentiableAt.hasDerivAt⟩
end Papers.GeneralFunctional.AteApplicationComponents

namespace Papers.GeneralFunctional.AteApplicationComponents
/-- [The binary raw auxiliary along an affine density path equals its explicit rational expression](goal).

The conclusion in notation is `rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) = fun z => ((if z.2 = true then 1 else -1) * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true)) + t * ((if z.2 = true then 1 else -1) * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true)))) / (p (z, false) + p (z, true) + t * (d.1 (z, false) + d.1 (z, true)))`. -/
lemma binary_rawAlpha_affine_curve {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool) (t : ℝ) :
    rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)=
      (fun z =>
        (((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))+
          t*((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))))/
        ((p (z,false)+p (z,true))+t*(d.1 (z,false)+d.1 (z,true)))) := by
  funext z
  change ((if z.2 then (1 : ℝ) else -1)*
    ((p ((z.1,false),false)+t*d.1 ((z.1,false),false))+(p ((z.1,false),true)+t*d.1 ((z.1,false),true))+
      (p ((z.1,true),false)+t*d.1 ((z.1,true),false))+(p ((z.1,true),true)+t*d.1 ((z.1,true),true))))/
    ((p (z,false)+t*d.1 (z,false))+(p (z,true)+t*d.1 (z,true)))=_
  congr 1 <;> ring

/-- [The two-parameter binary raw auxiliary is the arm sign times the total mass of the perturbed four-cell density divided by its perturbed current treatment-cell mass](goal).

The conclusion in notation is `rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) = fun z => ((if z.2 = true then 1 else -1) * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true)) + s * ((if z.2 = true then 1 else -1) * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true))) + t * ((if z.2 = true then 1 else -1) * (e.1 ((z.1, false), false) + e.1 ((z.1, false), true) + e.1 ((z.1, true), false) + e.1 ((z.1, true), true)))) / (p (z, false) + p (z, true) + s * (d.1 (z, false) + d.1 (z, true)) + t * (e.1 (z, false) + e.1 (z, true)))`. -/
lemma binary_rawAlpha_two_parameter_curve {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool) (s t : ℝ) :
    rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)=
      (fun z =>
        (((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))+
          s*((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))+
          t*((if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true))))/
        ((p (z,false)+p (z,true))+s*(d.1 (z,false)+d.1 (z,true))+t*(e.1 (z,false)+e.1 (z,true)))) := by
  funext z
  change ((if z.2 then (1 : ℝ) else -1)*
    ((p ((z.1,false),false)+s*d.1 ((z.1,false),false)+t*e.1 ((z.1,false),false))+
      (p ((z.1,false),true)+s*d.1 ((z.1,false),true)+t*e.1 ((z.1,false),true))+
      (p ((z.1,true),false)+s*d.1 ((z.1,true),false)+t*e.1 ((z.1,true),false))+
      (p ((z.1,true),true)+s*d.1 ((z.1,true),true)+t*e.1 ((z.1,true),true))))/
    ((p (z,false)+s*d.1 (z,false)+t*e.1 (z,false))+(p (z,true)+s*d.1 (z,true)+t*e.1 (z,true)))=_
  congr 1 <;> ring
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd). Then [There is one positive bound R for the measurable binary auxiliary numerator, denominator and their first-direction coefficients; almost everywhere the denominator is at least l and the absolute values of all four coefficients are at most R](goal).

The conclusion in notation is `have sign := fun z => if z.2 = true then 1 else -1; have n := fun z => sign z * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true)); have a := fun z => sign z * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true)); ∃ R, 0 < R ∧ Measurable n ∧ (Measurable fun z => p (z, false) + p (z, true)) ∧ Measurable a ∧ (Measurable fun z => d.1 (z, false) + d.1 (z, true)) ∧ ∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, l ≤ p (z, false) + p (z, true) ∧ |n z| ≤ R ∧ |p (z, false) + p (z, true)| ≤ R ∧ |a z| ≤ R ∧ |d.1 (z, false) + d.1 (z, true)| ≤ R`. -/
lemma binary_rawAlpha_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    let sign := fun z : X × Bool => if z.2 then (1 : ℝ) else -1
    let n := fun z : X × Bool => sign z*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
    let a := fun z : X × Bool => sign z*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
    ∃ R : ℝ, 0 < R ∧ Measurable n ∧
      Measurable (fun z : X × Bool => p (z,false)+p (z,true)) ∧ Measurable a ∧
      Measurable (fun z : X × Bool => d.1 (z,false)+d.1 (z,true)) ∧
      ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
        l ≤ p (z,false)+p (z,true) ∧ |n z| ≤ R ∧ |p (z,false)+p (z,true)| ≤ R ∧
          |a z| ≤ R ∧ |d.1 (z,false)+d.1 (z,true)| ≤ R := by
  dsimp only
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  let R := 1+8*|u|+4*N
  have hR : 0 < R := by dsimp only [R];positivity
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hDir := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) d.1 N hN hNorm.1
  have hDirZ := (Measure.ae_ae_of_ae_prod hDir).mono fun _ hz => Measure.ae_count_iff.mp hz
  have hDirX := (Measure.ae_ae_of_ae_prod hDirZ).mono fun _ hx => Measure.ae_count_iff.mp hx
  have hAllDir := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hDirX
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAd.2.2.2
  have hp : Measurable p := hAd.2.1.1
  have hg : Measurable d.1 := hd.1
  have hSignBool : Measurable (fun b : Bool => if b then (1 : ℝ) else -1) := measurable_of_countable _
  have hSign : Measurable (fun z : X × Bool => if z.2 then (1 : ℝ) else -1) := hSignBool.comp measurable_snd
  refine ⟨R,hR,?_,?_,?_,?_,?_⟩
  · apply hSign.mul
    exact (((hp.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const)).add
      (hp.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const))).add
      (hp.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const))).add
      (hp.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const))
  · exact (hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const))
  · apply hSign.mul
    exact (((hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const)).add
      (hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const))).add
      (hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const))).add
      (hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_const))
  · exact (hg.comp (measurable_id.prodMk measurable_const)).add (hg.comp (measurable_id.prodMk measurable_const))
  · filter_upwards [hSlices,hAllDir] with z hz hdz
    have hff := hz.1 (false,false)
    have hft := hz.1 (false,true)
    have htf := hz.1 (true,false)
    have htt := hz.1 (true,true)
    have hdf := hz.1 (z.2,false)
    have hdt := hz.1 (z.2,true)
    change l/2 ≤ p ((z.1,false),false) ∧ p ((z.1,false),false) ≤ 2*u at hff
    change l/2 ≤ p ((z.1,false),true) ∧ p ((z.1,false),true) ≤ 2*u at hft
    change l/2 ≤ p ((z.1,true),false) ∧ p ((z.1,true),false) ≤ 2*u at htf
    change l/2 ≤ p ((z.1,true),true) ∧ p ((z.1,true),true) ≤ 2*u at htt
    change l/2 ≤ p (z,false) ∧ p (z,false) ≤ 2*u at hdf
    change l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u at hdt
    have hS : |(if z.2 then (1 : ℝ) else -1)|=1 := by cases z.2 <;> norm_num
    have hTotal : 0 ≤ p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true) := by
      linarith [hff.1,hft.1,htf.1,htt.1]
    have hDTotal : |d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)| ≤ 4*N := by
      apply abs_le.mpr
      have h₁ := abs_le.mp (hdz false false)
      have h₂ := abs_le.mp (hdz false true)
      have h₃ := abs_le.mp (hdz true false)
      have h₄ := abs_le.mp (hdz true true)
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
    refine ⟨by linarith [hdf.1,hdt.1],?_,?_,?_,?_⟩
    · rw [abs_mul,hS,one_mul,abs_of_nonneg hTotal]
      dsimp only [R]
      linarith [hff.2,hft.2,htf.2,htt.2,le_abs_self u]
    · rw [abs_of_nonneg (show 0 ≤ p (z,false)+p (z,true) by linarith [hdf.1,hdt.1])]
      dsimp only [R]
      linarith [hdf.2,hdt.2,le_abs_self u]
    · rw [abs_mul,hS,one_mul]
      exact hDTotal.trans (by dsimp only [R];linarith [abs_nonneg u])
    · exact (abs_add_le _ _).trans ((add_le_add (hdz z.2 false) (hdz z.2 true)).trans
        (by dsimp only [R];linarith [abs_nonneg u]))
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd). Then [The raw binary auxiliary remains in reference L2 on a positive two-sided time neighborhood, and its L2 class has the designated first nuisance derivative at zero](goal). -/
lemma binary_rawAlpha_first_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      MemLp (rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
        2 (μX.prod (Measure.count : Measure Bool))) ∧
    HasDerivAt (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
      (rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d) 0 := by
  let sign := fun z : X × Bool => if z.2 then (1 : ℝ) else -1
  let n := fun z : X × Bool => sign z*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
  let m := fun z : X × Bool => p (z,false)+p (z,true)
  let a := fun z : X × Bool => sign z*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
  let b := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
  obtain ⟨R,hR,hn,hm,ha,hb,hCoeff⟩ := binary_rawAlpha_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hD := hasDerivAt_L2_affine_ratio (μX.prod (Measure.count : Measure Bool)) n m a b hn hm ha hb l R hl hR hCoeff
  obtain ⟨δ,hδ,hMem⟩ := affine_ratio_local_memLp (μX.prod (Measure.count : Measure Bool)) n m a b hn hm ha hb l R hl hR hCoeff
  have hFn (t : ℝ) : rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)=
      (fun z => (n z+t*a z)/(m z+t*b z)) := binary_rawAlpha_affine_curve p q d t
  have hCurve : (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
      (rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))=
      (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z => (n z+t*a z)/(m z+t*b z))) := by
    funext t
    exact congrArg (presentationL2 (μX.prod (Measure.count : Measure Bool))) (hFn t)
  constructor
  · refine ⟨δ,hδ,?_⟩
    intro t ht
    rw [hFn]
    exact hMem t ht
  · have hActual := hD.differentiableAt
    rw [← hCurve] at hActual
    exact hActual.hasDerivAt
end Papers.GeneralFunctional.AteApplicationComponents
namespace Papers.GeneralFunctional.AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he). Then [The binary auxiliary has a positive L2 differentiability rectangle and the mixed derivative equals the rational coefficient divided by the cubed arm mass](goal). -/
lemma binary_rawAlpha_mixed {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    let n := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
    let m := fun z : X × Bool => p (z,false)+p (z,true)
    let ad := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
    let bd := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
    let ae := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true))
    let be := fun z : X × Bool => e.1 (z,false)+e.1 (z,true)
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod (Measure.count : Measure Bool)) ∧
      HasDerivAt (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
        (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice)
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z =>
        (2*n z*bd z*be z-ad z*m z*be z-ae z*m z*bd z)/(m z)^3)) 0 := by
  dsimp only
  obtain ⟨Rd,hRd,hn,hm,had,hbd,hCd⟩ := binary_rawAlpha_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  obtain ⟨Re,hRe,_hn,_hm,hae,hbe,hCe⟩ := binary_rawAlpha_coefficients μX l u hl model P Q p q hAd normG normK hG hK e he
  let n := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
  let m := fun z : X × Bool => p (z,false)+p (z,true)
  let ad := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
  let bd := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
  let ae := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true))
  let be := fun z : X × Bool => e.1 (z,false)+e.1 (z,true)
  let R := Rd+Re
  have hR : 0 < R := add_pos hRd hRe
  have hCoeff : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      l ≤ m z ∧ |n z| ≤ R ∧ |m z| ≤ R ∧ |ad z| ≤ R ∧ |bd z| ≤ R ∧ |ae z| ≤ R ∧ |be z| ≤ R := by
    filter_upwards [hCd,hCe] with z hz hez
    obtain ⟨hl0,hnR,hmR,hadR,hbdR⟩ := hz
    obtain ⟨_hl0,_hnR,_hmR,haeR,hbeR⟩ := hez
    exact ⟨hl0,hnR.trans (by dsimp only [R];linarith),hmR.trans (by dsimp only [R];linarith),
      hadR.trans (by dsimp only [R];linarith),hbdR.trans (by dsimp only [R];linarith),
      haeR.trans (by dsimp only [R];linarith),hbeR.trans (by dsimp only [R];linarith)⟩
  have hCurve (s t : ℝ) : rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t)=
      (fun z => (n z+s*ad z+t*ae z)/(m z+s*bd z+t*be z)) :=
    binary_rawAlpha_two_parameter_curve p q d e s t
  obtain ⟨a,b,ha,hb,hRect⟩ := affine_ratio_rectangle_regular (μX.prod (Measure.count : Measure Bool))
    n m ad bd ae be hn hm had hbd hae hbe l R hl hR hCoeff
  refine ⟨⟨a,b,ha,hb,?_⟩,?_⟩
  · intro s t hs ht
    constructor
    · rw [hCurve s t]
      exact (hRect s t hs ht).1
    · have hFn : (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))=
          (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z => (n z+s*ad z+v*ae z)/(m z+s*bd z+v*be z))) := by
        funext v
        exact congrArg (presentationL2 (μX.prod (Measure.count : Measure Bool))) (hCurve s v)
      simpa only [hFn] using (hRect s t hs ht).2
  · have hOuter : (fun s => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice)
          (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)=
          (fun s => deriv (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
            (fun z => (n z+s*ad z+t*ae z)/(m z+s*bd z+t*be z))) 0) := by
        funext s
        change deriv (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t))) 0=_
        congr 1
        funext t
        exact congrArg (presentationL2 (μX.prod (Measure.count : Measure Bool))) (hCurve s t)
    rw [hOuter]
    exact hasDerivAt_L2_mixed_affine_ratio (μX.prod (Measure.count : Measure Bool)) n m ad bd ae be
      hn hm had hbd hae hbe l R hl hR hCoeff

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK e`)](hyp:he). Then [There is a positive parameter rectangle on which the binary auxiliary belongs to L2 and its L2 curve in the second parameter is differentiable at every point; at zero, the first derivative in direction e along the d path has derivative equal to the declared mixed L2 derivative](goal).

The conclusion in notation is `(∃ a b, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ), |s| < a → |t| < b → MemLp (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod Measure.count) ∧ HasDerivAt (fun v => presentationL2 (μX.prod Measure.count) (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) (deriv (fun v => presentationL2 (μX.prod Measure.count) (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧ HasDerivAt (fun s => nuisanceFirst (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e) (nuisanceSecond (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q d e) 0`. -/
lemma binary_rawAlpha_mixed_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 (μX.prod (Measure.count : Measure Bool)) ∧
      HasDerivAt (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
        (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 (μX.prod (Measure.count : Measure Bool))
          (rawAlpha binaryAlphaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice)
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e) 0 := by
  obtain ⟨hRect,hD⟩ := binary_rawAlpha_mixed μX l u hl model P Q p q hAd normG normK hG hK d hd e he
  exact ⟨hRect,hD.differentiableAt.hasDerivAt⟩
end Papers.GeneralFunctional.AteApplicationComponents

namespace Papers.GeneralFunctional.AteApplicationComponents
/-- Assume [`f` equals `g` almost everywhere under `μ`](hyp:h). Then [Almost-everywhere equal functions give equal L2 presentation classes](goal). -/
lemma presentationL2_congr_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (h : f =ᵐ[μ] g) : presentationL2 μ f=presentationL2 μ g := by
  classical
  by_cases hf : MemLp f 2 μ
  · have hg := hf.ae_eq h
    simp only [presentationL2,dif_pos hf,dif_pos hg]
    exact hf.toLp_congr hg h
  · have hg : ¬MemLp g 2 μ := by
      intro hg
      exact hf (hg.ae_eq h.symm)
    simp only [presentationL2,dif_neg hf,dif_neg hg]

/-- With [square integrability of `f` under `μ`](hyp:hf); [square integrability of `g` under `μ`](hyp:hg), [The exact identity `presentationL2 μ (f + g) = presentationL2 μ f + presentationL2 μ g` holds](goal). -/
lemma presentationL2_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    presentationL2 μ (f+g)=presentationL2 μ f+presentationL2 μ g := by
  simp only [presentationL2,dif_pos hf,dif_pos hg,dif_pos (hf.add hg)]
  exact MemLp.toLp_add hf hg

/-- Assume [finite Lp membership (`MemLp f 2 μ`)](hyp:hf). Then [Passing a function to its L2 class commutes with scalar multiplication](goal).

In notation: `presentationL2 μ (a • f) = a • presentationL2 μ f`. -/
lemma presentationL2_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (a : ℝ) (hf : MemLp f 2 μ) :
    presentationL2 μ (a • f)=a • presentationL2 μ f := by
  simp only [presentationL2,dif_pos hf,dif_pos (hf.const_smul a)]
  exact MemLp.toLp_const_smul a hf
end Papers.GeneralFunctional.AteApplicationComponents