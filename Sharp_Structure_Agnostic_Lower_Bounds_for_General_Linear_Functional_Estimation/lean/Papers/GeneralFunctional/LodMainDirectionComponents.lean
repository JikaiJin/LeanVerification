module
public import Papers.GeneralFunctional.LodTargetHessianComponents
public import Papers.GeneralFunctional.AteDirectionFeasibilityComponents
public import Papers.GeneralFunctional.DsMainDirectionComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.LodMainDirectionComponents
open AteRawDirectionComponents AteDirectionFeasibilityComponents LodTargetSliceComponents LodTargetHessianComponents

/-- For [the raw training density `p`](hyp:p), [the covariate profile `ψ`](hyp:ψ), define [the treated mean direction modulated by g(1−g)ψ at each covariate, where g is the raw treated arm mean](goal).

Modulates the treated response-mean direction by g times one minus g and a covariate profile, retaining its physical target companion. -/
noncomputable def treatedLogitDirection {X : Type*} (p : (X × Bool) × Bool → ℝ) (ψ : X → ℝ) :
    RawDirection (X × Bool) Bool :=
  modulateRaw (fun x => binaryArmMean p true x*(1-binaryArmMean p true x)*ψ x) (binaryTreatedMeanDirection p)

/-- Assume [`p` is measurable](hyp:hp). Then [The actual binary conditional arm mean is measurable for a measurable joint density](goal). -/
lemma arm_mean_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) (d : Bool) :
    Measurable (binaryArmMean p d) := by
  have ht : Measurable (fun x : X => p ((x,d),true)) := hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hf : Measurable (fun x : X => p ((x,d),false)) := hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  exact ht.div (hf.add ht)

/-- Assume [`g` is measurable](hyp:hg); [`ν {x | g x ≠ 1/2}` is positive](hyp:hMass). Then [Positive measure of g different from one half supplies a measurable positive-mass set on one strict side of one half](goal). -/
lemma one_sided_set {X : Type*} [MeasurableSpace X] (ν : Measure X) (g : X → ℝ) (hg : Measurable g)
    (hMass : 0 < ν {x | g x ≠ 1/2}) :
    ∃ S : Set X,MeasurableSet S ∧ 0 < ν S ∧
      ((∀ x ∈ S,1/2 < g x) ∨ (∀ x ∈ S,g x < 1/2)) := by
  classical
  let U := {x | (1 : ℝ)/2 < g x}
  let L := {x | g x < (1 : ℝ)/2}
  have hU : MeasurableSet U := measurableSet_lt measurable_const hg
  have hL : MeasurableSet L := measurableSet_lt hg measurable_const
  by_cases hu : 0 < ν U
  · exact ⟨U,hU,hu,Or.inl (fun x hx => hx)⟩
  · have hu0 : ν U=0 := le_antisymm (le_of_not_gt hu) bot_le
    have hUnion : {x | g x ≠ 1/2}=U ∪ L := by
      ext x
      change (g x ≠ 1/2) ↔ (1/2 < g x ∨ g x < 1/2)
      constructor
      · intro hx
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · exact Or.inr hlt
        · exact Or.inl hgt
      · intro hx
        rcases hx with hgt | hlt
        · exact ne_of_gt hgt
        · exact ne_of_lt hlt
    have hl : 0 < ν L := by
      by_contra hn
      have hl0 : ν L=0 := le_antisymm (le_of_not_gt hn) bot_le
      have hZero : ν {x | g x ≠ 1/2} ≤ 0 := by
        rw [hUnion]
        exact (measure_union_le U L).trans (by simp [hu0,hl0])
      exact (not_lt_of_ge hZero) hMass
    exact ⟨L,hL,hl,Or.inr (fun x hx => hx)⟩

/-- Assume [the quantified bounds `∀ (o : (X × Bool) × Bool), 0 < p o`](hyp:hPos). Then [Strictly positive joint cells put the actual binary conditional response mean strictly between zero and one](goal).

In notation: `0 < binaryArmMean p d x ∧ binaryArmMean p d x < 1`. -/
lemma arm_mean_mem_Ioo {X : Type*} (p : (X × Bool) × Bool → ℝ)
    (hPos : ∀ o,0 < p o) (x : X) (d : Bool) :
    0 < binaryArmMean p d x ∧ binaryArmMean p d x < 1 :=
  LodScoreComponents.mean_mem_Ioo p (x,d) (hPos ((x,d),false)) (hPos ((x,d),true))

/-- Assume [the quantified bounds and implications `∀ o,0 < p o`](hyp:hPos), and [the quantified bounds and implications `∀ x,|ψ x| ≤ 1`](hyp:hψ). Then [Bounds the logit-scale multiplier globally for every globally unit-bounded profile](goal).

The conclusion in notation is `|binaryArmMean p true x * (1 - binaryArmMean p true x) * ψ x| ≤ 1`. -/
lemma logit_scale_bound {X : Type*} (p : (X × Bool) × Bool → ℝ) (ψ : X → ℝ)
    (hPos : ∀ o,0 < p o) (hψ : ∀ x,|ψ x| ≤ 1) (x : X) :
    |binaryArmMean p true x*(1-binaryArmMean p true x)*ψ x| ≤ 1 := by
  have hg := arm_mean_mem_Ioo p hPos x true
  have hG0 : 0 ≤ binaryArmMean p true x*(1-binaryArmMean p true x) := mul_nonneg hg.1.le (by linarith [hg.2])
  have hG1 : binaryArmMean p true x*(1-binaryArmMean p true x) ≤ 1 := by nlinarith [sq_nonneg (binaryArmMean p true x)]
  rw [abs_mul,abs_of_nonneg hG0]
  exact (mul_le_mul_of_nonneg_left (hψ x) hG0).trans (by simpa only [mul_one] using hG1)

/-- Assume [measurability of `p`](hyp:hp), and [measurability of `ψ`](hyp:hψ). Then [Both physical coordinates of the logit-scaled treated direction are measurable](goal).

The conclusion in notation is `Measurable (LodMainDirectionComponents.treatedLogitDirection p ψ).1 ∧ Measurable (LodMainDirectionComponents.treatedLogitDirection p ψ).2`. -/
lemma treated_direction_measurable {X : Type*} [MeasurableSpace X]
    (p : (X × Bool) × Bool → ℝ) (ψ : X → ℝ) (hp : Measurable p) (hψ : Measurable ψ) :
    Measurable (treatedLogitDirection p ψ).1 ∧ Measurable (treatedLogitDirection p ψ).2 := by
  have hg := arm_mean_measurable p hp true
  have ha : Measurable (fun x : X => binaryArmMean p true x*(1-binaryArmMean p true x)*ψ x) :=
    (hg.mul (measurable_const.sub hg)).mul hψ
  have hOld := binary_directions_measurable p hp
  constructor
  · exact (ha.comp (measurable_fst.comp measurable_fst)).mul hOld.2.2.1
  · change Measurable (fun z : X × Bool => (binaryArmMean p true z.1*(1-binaryArmMean p true z.1)*ψ z.1)*0)
    simpa only [mul_zero] using (measurable_const : Measurable (fun _ : X × Bool => (0 : ℝ)))

/-- [The treated logit direction has exact pointwise response projection and target centering](goal). -/
lemma treated_direction_projection_centering {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (ψ : X → ℝ) :
    (∀ x d,(treatedLogitDirection p ψ).1 ((x,d),false)+(treatedLogitDirection p ψ).1 ((x,d),true)=
      (treatedLogitDirection p ψ).2 (x,d)) ∧
    (∀ x,(treatedLogitDirection p ψ).2 (x,false)+(treatedLogitDirection p ψ).2 (x,true)=0) := by
  have hOld := (binary_direction_projection_and_centering p).2.1
  constructor
  · intro x d
    change (binaryArmMean p true x*(1-binaryArmMean p true x)*ψ x)*(binaryTreatedMeanDirection p).1 ((x,d),false)+
      (binaryArmMean p true x*(1-binaryArmMean p true x)*ψ x)*(binaryTreatedMeanDirection p).1 ((x,d),true)=_
    rw [← mul_add,hOld]
    rfl
  · intro x
    simp only [treatedLogitDirection,modulateRaw,binaryTreatedMeanDirection,mul_zero,add_zero]

/-- [The original binary alpha is globally invariant under the treated logit direction for every affine parameter](goal). -/
lemma treated_alpha_invariance {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (ψ : X → ℝ) (t : ℝ) :
    rawAlpha binaryAlphaSlice (Definitions.affineDensity p (treatedLogitDirection p ψ).1 t)
      (Definitions.affineDensity q (treatedLogitDirection p ψ).2 t)=rawAlpha binaryAlphaSlice p q := by
  funext z
  have h := congrFun (treated_mean_alpha_invariance p q (t*(binaryArmMean p true z.1*(1-binaryArmMean p true z.1)*ψ z.1))) z
  simpa only [rawAlpha,Definitions.selectedAlpha,binaryAlphaSlice,Definitions.affineDensity,
    treatedLogitDirection,modulateRaw,binaryTreatedMeanDirection,mul_assoc] using h

/-- With [for every `(i : Bool × Bool)`, strict positivity of `p ((x, i.1), i.2)`](hyp:hPos), [Computes the actual first slice derivative with every physical target-weight contribution on positive joint cells](goal). -/
lemma raw_first_formula {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool) (x : X)
    (hPos : ∀ i : Bool × Bool,0 < p ((x,i.1),i.2)) :
    let V := fun i : Bool × Bool => (d.2 (x,false)+d.2 (x,true))*Real.log (p ((x,i.1),i.2))+
      (q (x,false)+q (x,true))*(d.1 ((x,i.1),i.2)/p ((x,i.1),i.2))
    sliceTargetFirst lodTargetSlice p q d x=(V (true,true)-V (true,false))-(V (false,true)-V (false,false)) := by
  change deriv (fun t => lodTargetSlice x
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) x).1
    (Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) x).2) 0 = _
  have hP (t : ℝ) : Definitions.affineDensity p d.1 t=Definitions.twoParameterDensity p d.1 d.1 0 t := by
    funext o
    simp only [Definitions.affineDensity,Definitions.twoParameterDensity,zero_mul,add_zero]
  have hQ (t : ℝ) : Definitions.affineDensity q d.2 t=Definitions.twoParameterDensity q d.2 d.2 0 t := by
    funext z
    simp only [Definitions.affineDensity,Definitions.twoParameterDensity,zero_mul,add_zero]
  simp_rw [hP,hQ,LodTargetRegularityComponents.target_slice_two_parameter_curve]
  have hD := LodTargetRegularityComponents.weighted_affine_odds_partials
    (fun i : Bool × Bool => p ((x,i.1),i.2)) (fun i => d.1 ((x,i.1),i.2)) (fun i => d.1 ((x,i.1),i.2))
    (q (x,false)+q (x,true)) (d.2 (x,false)+d.2 (x,true)) (d.2 (x,false)+d.2 (x,true))
    0 0 (by intro i;simpa only [zero_mul,add_zero] using hPos i)
  simpa only [zero_mul,add_zero] using hD.1.deriv

/-- With [for every `(i : Bool × Bool)`, strict positivity of `p ((x, i.1), i.2)`](hyp:hPos), [Computes the full raw mixed integrand for the unit propensity direction and logit-scaled treated direction, including its nonzero target companion](goal). -/
lemma mixed_profile_formula {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (ψ : X → ℝ) (x : X)
    (hPos : ∀ i : Bool × Bool,0 < p ((x,i.1),i.2)) :
    lodTargetMixedIntegrand p q (binaryPropensityDirection p) (treatedLogitDirection p ψ) x=
      -(q (x,false)+q (x,true))*ψ x/binaryPropensity p x := by
  have hmT := (add_pos (hPos (true,false)) (hPos (true,true))).ne'
  have hmF := (add_pos (hPos (false,false)) (hPos (false,true))).ne'
  have hCov : p ((x,false),false)+p ((x,false),true)+(p ((x,true),false)+p ((x,true),true)) ≠ 0 :=
    (add_pos (add_pos (hPos (false,false)) (hPos (false,true))) (add_pos (hPos (true,false)) (hPos (true,true)))).ne'
  dsimp only [lodTargetMixedIntegrand,binaryPropensityDirection,treatedLogitDirection,modulateRaw,
    binaryTreatedMeanDirection,binaryArmMean,binaryTreatmentMass,binaryCovariateMass,binaryPropensity]
  simp only [Bool.false_eq_true,↓reduceIte,mul_zero,zero_mul,add_zero]
  field_simp [hmT,hmF,hCov,(hPos (true,false)).ne',(hPos (true,true)).ne']
  ring

/-- Assume [for every `i : Bool × Bool`, `p ((x,i.1),i.2)` is positive](hyp:hPos). Then [Computes the full raw diagonal integrand for the logit-scaled treated direction](goal). -/
lemma diagonal_profile_formula {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (ψ : X → ℝ) (x : X)
    (hPos : ∀ i : Bool × Bool,0 < p ((x,i.1),i.2)) :
    lodTargetMixedIntegrand p q (treatedLogitDirection p ψ) (treatedLogitDirection p ψ) x=
      (q (x,false)+q (x,true))*(2*binaryArmMean p true x-1)*(ψ x)^2 := by
  have hmT := (add_pos (hPos (true,false)) (hPos (true,true))).ne'
  dsimp only [lodTargetMixedIntegrand,treatedLogitDirection,modulateRaw,binaryTreatedMeanDirection,
    binaryArmMean,binaryTreatmentMass]
  simp only [Bool.false_eq_true,↓reduceIte,mul_zero,zero_mul,add_zero]
  field_simp [hmT,(hPos (true,false)).ne',(hPos (true,true)).ne']
  ring

/-- Assume [the quantified bounds `∀ (i : Bool × Bool), 0 < p ((x, i.1), i.2)`](hyp:hPos). Then [Computes the first slice derivative for the logit-scaled treated direction](goal).

In notation: `sliceTargetFirst LodTargetSliceComponents.lodTargetSlice p q (LodMainDirectionComponents.treatedLogitDirection p ψ) x = (q (x, false) + q (x, true)) * ψ x`. -/
lemma first_profile_formula {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (ψ : X → ℝ) (x : X)
    (hPos : ∀ i : Bool × Bool,0 < p ((x,i.1),i.2)) :
    sliceTargetFirst lodTargetSlice p q (treatedLogitDirection p ψ) x=(q (x,false)+q (x,true))*ψ x := by
  rw [raw_first_formula p q _ x hPos]
  have hmT := (add_pos (hPos (true,false)) (hPos (true,true))).ne'
  dsimp only [treatedLogitDirection,modulateRaw,binaryTreatedMeanDirection,binaryArmMean,binaryTreatmentMass]
  simp only [Bool.false_eq_true,↓reduceIte,mul_zero,zero_mul,add_zero,zero_add]
  field_simp [hmT,(hPos (true,false)).ne',(hPos (true,true)).ne']
  ring

/-- With [for every `(o : (X × Bool) × Bool)`, strict positivity of `p o`](hyp:hPos); [for every `(o : (X × Bool) × Bool)`, the bound `p o ≤ u`](hyp:hUpper), [Positive bounded joint cells bound the actual raw covariate mass](goal). -/
lemma covariate_mass_bounds {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (u : ℝ) (hPos : ∀ o,0 < p o) (hUpper : ∀ o,p o ≤ u) (x : X) :
    0 < binaryCovariateMass p x ∧ binaryCovariateMass p x ≤ 4*u := by
  constructor
  · exact add_pos (add_pos (hPos ((x,false),false)) (hPos ((x,false),true)))
      (add_pos (hPos ((x,true),false)) (hPos ((x,true),true)))
  · dsimp only [binaryCovariateMass,binaryTreatmentMass]
    linarith [hUpper ((x,false),false),hUpper ((x,false),true),hUpper ((x,true),false),hUpper ((x,true),true)]

/-- Assume [`u` is nonnegative](hyp:hu); [for every `o`, `p o` is positive](hyp:hPos); [for every `o`, `p o` is at most `u`](hyp:hUpper); [for every `x`, `|ψ x|` is at most `1`](hyp:hψ). Then [Bounds both physical coordinates of both directions globally from the original joint-density box](goal). -/
lemma profiles_bounded {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (ψ : X → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hPos : ∀ o,0 < p o) (hUpper : ∀ o,p o ≤ u) (hψ : ∀ x,|ψ x| ≤ 1) :
    (∀ o,|(binaryPropensityDirection p).1 o| ≤ 4*u) ∧
    (∀ z,|(binaryPropensityDirection p).2 z| ≤ 4*u) ∧
    (∀ o,|(treatedLogitDirection p ψ).1 o| ≤ 4*u) ∧
    (∀ z,|(treatedLogitDirection p ψ).2 z| ≤ 4*u) := by
  have hSign (b : Bool) : |if b then (1 : ℝ) else -1|=1 := by cases b <;> norm_num
  have hX := covariate_mass_bounds p u hPos hUpper
  have hBern (x : X) (d y : Bool) : |if y then binaryArmMean p d x else 1-binaryArmMean p d x| ≤ 1 := by
    have hg := arm_mean_mem_Ioo p hPos x d
    cases y
    · rw [if_neg Bool.false_ne_true,abs_of_nonneg (by linarith [hg.2])]
      linarith [hg.1]
    · simpa only [ite_true,abs_of_pos hg.1] using hg.2.le
  have hOldE (o : (X × Bool) × Bool) : |(binaryTreatedMeanDirection p).1 o| ≤ 4*u := by
    rcases o with ⟨⟨x,d⟩,y⟩
    cases d
    · simp only [binaryTreatedMeanDirection,Bool.false_eq_true,↓reduceIte,abs_zero]
      positivity
    · change |(if y then (1 : ℝ) else -1)*binaryTreatmentMass p x true| ≤ 4*u
      have hM : 0 < binaryTreatmentMass p x true := add_pos (hPos ((x,true),false)) (hPos ((x,true),true))
      rw [abs_mul,hSign,one_mul,abs_of_pos hM]
      dsimp only [binaryTreatmentMass]
      linarith [hUpper ((x,true),false),hUpper ((x,true),true)]
  refine ⟨?_,?_,?_,?_⟩
  · intro o
    change |((if o.1.2 then (1 : ℝ) else -1)*binaryCovariateMass p o.1.1)*
      (if o.2 then binaryArmMean p o.1.2 o.1.1 else 1-binaryArmMean p o.1.2 o.1.1)| ≤ _
    rw [abs_mul,abs_mul,hSign,one_mul,abs_of_pos (hX o.1.1).1]
    exact (mul_le_mul_of_nonneg_left (hBern o.1.1 o.1.2 o.2) (hX o.1.1).1.le).trans
      (by simpa only [mul_one] using (hX o.1.1).2)
  · intro z
    change |(if z.2 then (1 : ℝ) else -1)*binaryCovariateMass p z.1| ≤ _
    rw [abs_mul,hSign,one_mul,abs_of_pos (hX z.1).1]
    exact (hX z.1).2
  · intro o
    change |(binaryArmMean p true o.1.1*(1-binaryArmMean p true o.1.1)*ψ o.1.1)*(binaryTreatedMeanDirection p).1 o| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (logit_scale_bound p ψ hPos hψ o.1.1) (hOldE o) (abs_nonneg _) zero_le_one).trans_eq (by ring)
  · intro z
    change |(binaryArmMean p true z.1*(1-binaryArmMean p true z.1)*ψ z.1)*0| ≤ _
    simp only [mul_zero,abs_zero]
    positivity

/-- Assume [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable ψ`)](hyp:hψ); [nonnegativity of `u`](hyp:hu); [the quantified bounds `∀ (o : (X × Bool) × Bool), 0 < p o`](hyp:hPos); [the quantified bounds `∀ (o : (X × Bool) × Bool), p o ≤ u`](hyp:hUpper); [the quantified bounds `∀ (x : X), |ψ x| ≤ 1`](hyp:hψBound). Then [Both concrete directions have finite original reference gauges, are centered and satisfy the exact signed marginal projection](goal).

In notation: `have μ := (μX.prod Measure.count).prod Measure.count; have ν := μX.prod Measure.count; have normG := ReferenceDirectionNormComponents.referenceDensityGauge μ; have normK := ReferenceDirectionNormComponents.referenceDensityGauge ν; have d := AteRawDirectionComponents.binaryPropensityDirection p; have e := LodMainDirectionComponents.treatedLogitDirection p ψ; (FiniteRawDirection μ ν normG normK d ∧ RawCentered μX Measure.count Measure.count d ∧ (μ.withDensityᵥ d.1).map Prod.fst = ν.withDensityᵥ d.2) ∧ FiniteRawDirection μ ν normG normK e ∧ RawCentered μX Measure.count Measure.count e ∧ (μ.withDensityᵥ e.1).map Prod.fst = ν.withDensityᵥ e.2`. -/
lemma profiles_finite_and_coupled {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (p : (X × Bool) × Bool → ℝ) (ψ : X → ℝ) (hp : Measurable p) (hψ : Measurable ψ)
    (u : ℝ) (hu : 0 ≤ u) (hPos : ∀ o,0 < p o) (hUpper : ∀ o,p o ≤ u) (hψBound : ∀ x,|ψ x| ≤ 1) :
    let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
    let ν := μX.prod (Measure.count : Measure Bool)
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge μ
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge ν
    let d := binaryPropensityDirection p
    let e := treatedLogitDirection p ψ
    (FiniteRawDirection μ ν normG normK d ∧ RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d ∧
      (μ.withDensityᵥ d.1).map Prod.fst=ν.withDensityᵥ d.2) ∧
    (FiniteRawDirection μ ν normG normK e ∧ RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) e ∧
      (μ.withDensityᵥ e.1).map Prod.fst=ν.withDensityᵥ e.2) := by
  dsimp only
  have hDMeas := binary_directions_measurable p hp
  have hEMeas := treated_direction_measurable p ψ hp hψ
  have hBounds := profiles_bounded p ψ u hu hPos hUpper hψBound
  have hDF := bounded_direction_finite_gauge ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    (μX.prod (Measure.count : Measure Bool)) (binaryPropensityDirection p) hDMeas.1 hDMeas.2.1 (4*u)
    (ae_of_all _ hBounds.1) (ae_of_all _ hBounds.2.1)
  have hEF := bounded_direction_finite_gauge ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    (μX.prod (Measure.count : Measure Bool)) (treatedLogitDirection p ψ) hEMeas.1 hEMeas.2 (4*u)
    (ae_of_all _ hBounds.2.2.1) (ae_of_all _ hBounds.2.2.2)
  obtain ⟨hDP,_hOldEP,hDS,_hOldES⟩ := binary_direction_projection_and_centering p
  obtain ⟨hEP,hES⟩ := treated_direction_projection_centering p ψ
  have hDC := binary_centered_of_fiber_sums μX _ hDF.2.1 hDF.2.2.2.1 hDP hDS
  have hEC := binary_centered_of_fiber_sums μX _ hEF.2.1 hEF.2.2.2.1 hEP hES
  exact ⟨⟨hDF,hDC,binary_marginal_of_fiber_sums μX _ hDF.2.1 hDP⟩,
    ⟨hEF,hEC,binary_marginal_of_fiber_sums μX _ hEF.2.1 hEP⟩⟩

/-- Assume [the density representation `RepresentsDensity (binaryReference μX) P p`](hyp:hp). Then [The actual represented training covariate law is absolutely continuous with respect to the original covariate reference measure](goal).

The conclusion in notation is `(↑(P.map ⋯)).AbsolutelyContinuous μX`. -/
lemma covariate_absolute_continuity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) P p) :
    (P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X) ≪ μX := by
  have hAC : (P : Measure ((X × Bool) × Bool)) ≪ binaryReference μX := by
    rw [← hp.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hRef := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod (Measure.count : Measure Bool)) (ν := (Measure.count : Measure Bool)))
  exact (hRef.mono_left hAC).absolutelyContinuous

/-- Assume [absolute continuity `ν ≪ μ`](hyp:hAC), and [positivity `0 < ν S`](hyp:hS). Then [Absolute continuity transfers positive actual covariate mass to positive reference mass](goal).

The conclusion in notation is `0 < μ S`. -/
lemma positive_reference_mass {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (hAC : ν ≪ μ) (S : Set X) (hS : 0 < ν S) : 0 < μ S := by
  by_contra hn
  have hZero : μ S=0 := le_antisymm (le_of_not_gt hn) bot_le
  exact (ne_of_gt hS) (hAC hZero)

/-- Assume [positivity of `μ S`](hyp:hS); [absolute integrability (`Integrable f μ`)](hyp:hf); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, 0 ≤ f x`](hyp:hNonneg); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, x ∈ S → 0 < f x`](hyp:hPos). Then [An integrable nonnegative function strictly positive on a positive-mass set has strictly positive integral](goal).

In notation: `0 < ∫ (x : X), f x ∂μ`. -/
lemma positive_integral_on_set {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : 0 < μ S) (f : X → ℝ) (hf : Integrable f μ)
    (hNonneg : ∀ᵐ x ∂μ,0 ≤ f x) (hPos : ∀ᵐ x ∂μ,x ∈ S → 0 < f x) :
    0 < ∫ x,f x ∂μ := by
  have hN := integral_nonneg_of_ae hNonneg
  by_contra hn
  have hZero : (∫ x,f x ∂μ)=0 := le_antisymm (le_of_not_gt hn) hN
  have hAE := (integral_eq_zero_iff_of_nonneg_ae hNonneg hf).mp hZero
  have hNo : ∀ᵐ x ∂μ,x ∉ S := by
    filter_upwards [hAE,hPos] with x hx hpx
    intro hxs
    have hP := hpx hxs
    simp only [hx,Pi.zero_apply,lt_self_iff_false] at hP
  have hSZero : μ S=0 := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hNo
  exact (ne_of_gt hS) hSZero

/-- Assume [the quantified bounds and implications `∀ o,0 < p o`](hyp:hPos). Then [Strictly positive joint cells give a strictly positive actual propensity](goal).

The conclusion in notation is `0 < binaryPropensity p x`. -/
lemma propensity_pos {X : Type*} (p : (X × Bool) × Bool → ℝ) (hPos : ∀ o,0 < p o) (x : X) :
    0 < binaryPropensity p x := by
  exact div_pos (add_pos (hPos ((x,true),false)) (hPos ((x,true),true)))
    (add_pos (add_pos (hPos ((x,false),false)) (hPos ((x,false),true)))
      (add_pos (hPos ((x,true),false)) (hPos ((x,true),true))))

/-- Assume [an anchor density representation with positive lower and finite upper pointwise cell bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb); [positivity of `r`](hyp:hr); [measurability (`Measurable ψ`)](hyp:hψ); [the quantified bounds `∀ (x : X), |ψ x| ≤ 1`](hyp:hψBound). Then [Proves one common feasible invariant tuple and both original modulation rectangles on the unchanged LOD model with direct original density bounds](goal). -/
lemma concrete_profile_geometry {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (ψ : X → ℝ) (hψ : Measurable ψ) (hψBound : ∀ x,|ψ x| ≤ 1) :
    let B := 1+4*u
    let Qhat := trainingMarginal Phat
    let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Qhat
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
    let d := binaryPropensityDirection phat
    let e := treatedLogitDirection phat ψ
    ∃ ct : ℝ, 0 < ct ∧ ct ≤ (min (l/2) r)/(4*B) ∧
      Assumptions.MainDirectionsAt μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        model Phat Qhat p q normG normK d e e d ct ∧
      Assumptions.InvariantDirections phat qhat lodGammaSlice binaryAlphaSlice d e ct ∧
      Assumptions.TwoStepFeasibility μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat Qhat phat qhat d e e d ct ∧
      Assumptions.MainModulation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        model Phat Qhat d e e d e ∧
      RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat r Phat Qhat phat qhat d e ∧
      RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat r Phat Qhat phat qhat e d := by
  classical
  dsimp only
  let B := 1+4*u
  let Qhat := trainingMarginal Phat
  let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Qhat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  let d := binaryPropensityDirection phat
  let e := treatedLogitDirection phat ψ
  have hl := hb.2.1
  have hu : 0 < u := hl.trans_le hb.2.2.1
  have hp := hb.1
  have hPos : ∀ o,0 < phat o := fun o => hl.trans_le (hb.2.2.2 o).1
  have hUpper : ∀ o,phat o ≤ u := fun o => (hb.2.2.2 o).2
  have hB : 0 < B := by dsimp only [B];positivity
  have hUB : 4*u ≤ B := by dsimp only [B];linarith
  have hLaw : Phat ∈ binaryLocalLaws μX phat r l u := by
    refine ⟨phat,hp,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : ((X × Bool) × Bool) → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact ae_of_all _ fun o => ⟨by linarith [(hb.2.2.2 o).1],by linarith [(hb.2.2.2 o).2]⟩
  have hMember : (Phat,Qhat) ∈ model := ⟨hLaw,rfl⟩
  have hAnchor := AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u Phat Qhat hMember
  have hAnchorP : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
  rw [hAnchorP] at hAnchor
  have hPoint (x : X) (b y : Bool) : l ≤ phat ((x,b),y) ∧ phat ((x,b),y) ≤ u := hb.2.2.2 ((x,b),y)
  have hpBox : ∀ᵐ o ∂binaryReference μX,l ≤ phat o ∧ phat o ≤ u := ae_of_all _ (fun o => hb.2.2.2 o)
  have hBaseX := AteTargetRegularityComponents.binary_base_slice_bounds μX l u hl model Phat Qhat phat qhat hAnchor rfl
  have hBaseZ := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hBaseX
  have hQLower : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),l ≤ qhat z := hBaseZ.mono fun z hz => (hz.2 z.2).1
  have hProfiles := profiles_finite_and_coupled μX phat ψ hp.1 hψ u hu.le hPos hUpper hψBound
  have hBounds := profiles_bounded phat ψ u hu.le hPos hUpper hψBound
  have hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ B := ae_of_all _ fun o => (hBounds.1 o).trans hUB
  have hEG : ∀ᵐ o ∂binaryReference μX, |e.1 o| ≤ B := ae_of_all _ fun o => (hBounds.2.2.1 o).trans hUB
  have hDK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |d.2 z| ≤ B := ae_of_all _ fun z => (hBounds.2.1 z).trans hUB
  have hEK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |e.2 z| ≤ B := ae_of_all _ fun z => (hBounds.2.2.2 z).trans hUB
  have hDdata : Measurable d.1 ∧ Integrable d.1 (binaryReference μX) ∧ Measurable d.2 ∧
      Integrable d.2 (μX.prod (Measure.count : Measure Bool)) := ⟨hProfiles.1.1.1,hProfiles.1.1.2.1,hProfiles.1.1.2.2.1,hProfiles.1.1.2.2.2.1⟩
  have hEdata : Measurable e.1 ∧ Integrable e.1 (binaryReference μX) ∧ Measurable e.2 ∧
      Integrable e.2 (μX.prod (Measure.count : Measure Bool)) := ⟨hProfiles.2.1.1,hProfiles.2.1.2.1,hProfiles.2.1.2.2.1,hProfiles.2.1.2.2.2.1⟩
  obtain ⟨ct,hct,hCap,hData⟩ := bounded_binary_modulation_rectangle μX Phat Qhat phat qhat hp hAnchor.2.2.1 rfl
    l u r B hl hr hB hpBox hQLower d e hDdata hEdata hProfiles.1.2.2 hProfiles.2.2.2 hDG hEG hDK hEK
  have hJD := bounded_binary_joint_perturbation_and_modulation μX Phat Qhat phat qhat hp hAnchor.2.2.1 rfl
    l u r B hl hr hB hpBox hQLower hAnchor.1 d hProfiles.1.1 hProfiles.1.2.1 hProfiles.1.2.2 hDG hDK
  have hJE := bounded_binary_joint_perturbation_and_modulation μX Phat Qhat phat qhat hp hAnchor.2.2.1 rfl
    l u r B hl hr hB hpBox hQLower hAnchor.1 e hProfiles.2.1 hProfiles.2.2.1 hProfiles.2.2.2 hEG hEK
  obtain ⟨hDP,_hOldEP,hD0,_hOldE0⟩ := binary_direction_projection_and_centering phat
  obtain ⟨hEP,hE0⟩ := treated_direction_projection_centering phat ψ
  have hModC (ψ : X → ℝ) (hψ : Measurable ψ) (hBound : ∀ x, |ψ x| ≤ 1) :
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ d) ∧
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ e) :=
    ⟨binary_modulated_centered_of_fiber_sums μX d hProfiles.1.1.2.1 hProfiles.1.1.2.2.2.1 hDP hD0 ψ hψ hBound,
      binary_modulated_centered_of_fiber_sums μX e hProfiles.2.1.2.1 hProfiles.2.1.2.2.2.1 hEP hE0 ψ hψ hBound⟩
  have hAllRect (ψ : X → ℝ) (hψ : Measurable ψ) (hBound : ∀ x, |ψ x| ≤ 1) :=
    hData ψ hψ hBound (hModC ψ hψ hBound).1 (hModC ψ hψ hBound).2
  have hMain : Assumptions.MainDirectionsAt μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      model Phat Qhat (binaryPresentation μX Phat phat)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))) d e e d ct := by
    refine ⟨hct,?_⟩
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hProfiles.1.1,hJD.1⟩
    · exact ⟨hProfiles.2.1,hJE.1⟩
    · exact ⟨hProfiles.2.1,hJE.1⟩
    · exact ⟨hProfiles.1.1,hJD.1⟩
  have hM : ∀ x b,binaryTreatmentMass phat x b ≠ 0 := fun x b =>
    (add_pos (hPos ((x,b),false)) (hPos ((x,b),true))).ne'
  have hInv : Assumptions.InvariantDirections phat qhat lodGammaSlice binaryAlphaSlice d e ct := by
    intro t ht
    have hMt : ∀ x b, binaryTreatmentMass (Definitions.affineDensity phat d.1 t) x b ≠ 0 := by
      intro x b
      have hCell (y : Bool) : l/2 ≤ Definitions.affineDensity phat d.1 t ((x,b),y) := by
        have hb : |d.1 ((x,b),y)| ≤ B := (hBounds.1 ((x,b),y)).trans hUB
        have h0 : |(0 : ℝ)| ≤ B := by simpa only [abs_zero] using hB.le
        have hs := ht.trans hCap
        have ht0 : |(0 : ℝ)| ≤ (min (l/2) r)/(4*B) := by simpa only [abs_zero] using (hct.le.trans hCap)
        have h := two_parameter_density_box l u r B (phat ((x,b),y)) (d.1 ((x,b),y)) 0 t 0 hl hr hB
          (hPoint x b y) hb h0 hs ht0
        simpa only [Definitions.affineDensity,zero_mul,add_zero] using h.1
      have hmPos : 0 < binaryTreatmentMass (Definitions.affineDensity phat d.1 t) x b := by
        change 0 < (Definitions.affineDensity phat d.1 t) ((x,b),false)+(Definitions.affineDensity phat d.1 t) ((x,b),true)
        linarith [hCell false,hCell true]
      exact hmPos.ne'
    constructor
    · intro z
      change logOdds (rawGamma binaryGammaSlice (Definitions.affineDensity phat d.1 t) (Definitions.affineDensity qhat d.2 t) z)=
        logOdds (rawGamma binaryGammaSlice phat qhat z)
      exact congrArg logOdds (congrFun (propensity_gamma_invariance phat qhat t hM hMt) z)
    · intro z
      exact congrFun (treated_alpha_invariance phat qhat ψ t) z
  have hTwo : Assumptions.TwoStepFeasibility μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat phat qhat d e e d ct := by
    intro ψ hψ hBound
    have hRect := (hAllRect ψ hψ hBound).1
    exact ⟨fun _ _ => hRect,fun _ _ => Case1FeasibilityComponents.presented_rectangle_swap μX
      (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model
      Phat Qhat phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ct hRect⟩
  have hMods : Assumptions.MainModulation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      model Phat Qhat d e e d e := by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hJD.2
    · exact hJE.2
    · exact hJE.2
    · exact hJD.2
    · exact hJE.2
  have hOne := hAllRect (fun _ => 1) measurable_const (by intro x;norm_num)
  simp only [Case1GapComponents.modulateRaw_one] at hOne
  have hReg : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r Phat Qhat phat qhat d e := ⟨ct,ct,hct,hct,hOne.1,hOne.2⟩
  have hRegRev : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r Phat Qhat phat qhat e d := by
    refine ⟨ct,ct,hct,hct,Case1FeasibilityComponents.presented_rectangle_swap μX
      (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model
      Phat Qhat phat qhat d e ct hOne.1,?_⟩
    intro s t hs ht
    have hSP : Definitions.twoParameterDensity phat e.1 d.1 s t=Definitions.twoParameterDensity phat d.1 e.1 t s := by
      funext o;dsimp only [Definitions.twoParameterDensity];ring
    have hSQ : Definitions.twoParameterDensity qhat e.2 d.2 s t=Definitions.twoParameterDensity qhat d.2 e.2 t s := by
      funext z;dsimp only [Definitions.twoParameterDensity];ring
    rw [hSP,hSQ]
    exact hOne.2 t s ht hs
  exact ⟨ct,hct,hCap,hMain,hInv,hTwo,hMods,hReg,hRegRev⟩


/-- Assume [`l` is positive](hyp:hl); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model armContrastMap γ lodTargetSlice`)](hyp:hRep); [for every `PQ ∈ model`, `χ PQ.1 PQ.2` equals `Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2`](hyp:hActual); [for every `PQ ∈ model`, `PQ.2` equals `trainingMarginal PQ.1`](hyp:hNoShift); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q`)](hyp:hBase); [the direction `d` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q d`)](hyp:hd); [the direction `e` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q e`)](hyp:he); [a positive two-sided parameter rectangle realizes admissible probability laws with literal affine densities staying within both specified anchor-distance caps (`RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q d e`)](hyp:hRect). Then [Proves absolute first-slice integrability and identifies the actual statistical first derivative on a genuine model rectangle](goal). -/
lemma target_first_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ lodTargetSlice)
    (χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ)
    (hActual : ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2)
    (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × Bool) Bool)
    (hd : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q d e) :
    Integrable (sliceTargetFirst lodTargetSlice p q e) μX ∧
      targetFirstRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) P Q χ e=
        ∫ x,sliceTargetFirst lodTargetSlice p q e x ∂μX := by
  have hDom := LodTargetRegularityComponents.slice_differentiation_under_integral μX l u hl model phat qhat normG normK hG hK r hNoShift
  obtain ⟨a,b,ha,hb,_hPr,B₀,B₁,B₂,_hB₀,hB₁,_hB₂,hMeas,hBounds⟩ := hDom P Q p q hBase d e hd he hRect
  dsimp only at hMeas hBounds
  have h0a : |(0 : ℝ)| ≤ a := by simpa using ha.le
  have h0b : |(0 : ℝ)| ≤ b := by simpa using hb.le
  have hP0 (v : ℝ) : Definitions.twoParameterDensity p d.1 e.1 0 v=Definitions.affineDensity p e.1 v := by
    funext o;simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
  have hQ0 (v : ℝ) : Definitions.twoParameterDensity q d.2 e.2 0 v=Definitions.affineDensity q e.2 v := by
    funext o;simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
  have hM0 : AEStronglyMeasurable (sliceTargetFirst lodTargetSlice p q e) μX := by
    change AEStronglyMeasurable (fun x => sliceTargetFirst lodTargetSlice p q e x) μX
    simpa only [sliceTargetFirst,hP0,hQ0]
      using (hMeas 0 0 h0a h0b).2.1
  have hBound0 : ∀ᵐ x ∂μX,‖sliceTargetFirst lodTargetSlice p q e x‖ ≤ B₁ x := by
    filter_upwards [hBounds] with x hx
    simpa only [sliceTargetFirst,hP0,hQ0,Real.norm_eq_abs]
      using (hx 0 0 h0a h0b).2.2.2.1
  have hI : Integrable (sliceTargetFirst lodTargetSlice p q e) μX := hB₁.mono' hM0 hBound0
  have hFirst := Case1GapComponents.target_first_as_slice_integral μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r armContrastMap γ
    lodTargetSlice hRep hDom P Q p q d e hBase hd he hRect
  have hCong := DsMainDirectionComponents.target_first_congr_on_rectangle μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r χ
    (Definitions.CsTargetFunctional armContrastMap γ) hActual P Q p q d e hRect
  exact ⟨hI,hCong.trans hFirst⟩


/-- Assume [the quantified bounds and implications `∀ o,0 < p o`](hyp:hPos), and [positivity `0 < μX S`](hyp:hS), and [the quantitative bound `(∀ x ∈ S,1/2 < binaryArmMean p true x) ∨ (∀ x ∈ S,binaryArmMean p true x < 1/2)`](hyp:hSide), and [the almost-everywhere bounds `∀ᵐ x ∂μX,0 < q (x,false)+q (x,true)`](hyp:hWeight), and [integrability expressed by `Integrable (sliceTargetFirst lodTargetSlice p q (treatedLogitDirection p (S.indicator (fun _ => 1)))) μX`](hyp:hI₁), and [integrability expressed by `Integrable (lodTargetMixedIntegrand p q (binaryPropensityDirection p) (treatedLogitDirection p (S.indicator (fun _ => 1)))) μX`](hyp:hI₂), and [integrability expressed by `Integrable (lodTargetMixedIntegrand p q (treatedLogitDirection p (S.indicator (fun _ => 1))) (treatedLogitDirection p (S.indicator (fun _ => 1)))) μX`](hyp:hI₃). Then [The treated logit direction from the one-sided indicator profile has positive first target-slice integral, negative mixed target integral with the binary propensity direction, and nonzero diagonal mixed target integral](goal).

A positive-mass one-sided profile gives a positive first integral, negative mixed integral and nonzero diagonal integral.

The conclusion in notation is `have e := LodMainDirectionComponents.treatedLogitDirection p (S.indicator fun x => 1); 0 < ∫ (x : X), sliceTargetFirst LodTargetSliceComponents.lodTargetSlice p q e x ∂μX ∧ ∫ (x : X), LodTargetHessianComponents.lodTargetMixedIntegrand p q (AteRawDirectionComponents.binaryPropensityDirection p) e x ∂μX < 0 ∧ ∫ (x : X), LodTargetHessianComponents.lodTargetMixedIntegrand p q e e x ∂μX ≠ 0`. -/
lemma profile_integrals_nonzero {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hPos : ∀ o,0 < p o) (S : Set X) (hS : 0 < μX S)
    (hSide : (∀ x ∈ S,1/2 < binaryArmMean p true x) ∨ (∀ x ∈ S,binaryArmMean p true x < 1/2))
    (hWeight : ∀ᵐ x ∂μX,0 < q (x,false)+q (x,true))
    (hI₁ : Integrable (sliceTargetFirst lodTargetSlice p q (treatedLogitDirection p (S.indicator (fun _ => 1)))) μX)
    (hI₂ : Integrable (lodTargetMixedIntegrand p q (binaryPropensityDirection p) (treatedLogitDirection p (S.indicator (fun _ => 1)))) μX)
    (hI₃ : Integrable (lodTargetMixedIntegrand p q (treatedLogitDirection p (S.indicator (fun _ => 1))) (treatedLogitDirection p (S.indicator (fun _ => 1)))) μX) :
    let e := treatedLogitDirection p (S.indicator (fun _ => 1))
    0 < (∫ x,sliceTargetFirst lodTargetSlice p q e x ∂μX) ∧
      (∫ x,lodTargetMixedIntegrand p q (binaryPropensityDirection p) e x ∂μX) < 0 ∧
      (∫ x,lodTargetMixedIntegrand p q e e x ∂μX) ≠ 0 := by
  classical
  dsimp only
  let ψ : X → ℝ := S.indicator (fun _ => 1)
  let e := treatedLogitDirection p ψ
  have hF (x : X) := first_profile_formula p q ψ x (fun i => hPos ((x,i.1),i.2))
  have hM (x : X) := mixed_profile_formula p q ψ x (fun i => hPos ((x,i.1),i.2))
  have hD (x : X) := diagonal_profile_formula p q ψ x (fun i => hPos ((x,i.1),i.2))
  have hFirst : 0 < ∫ x,sliceTargetFirst lodTargetSlice p q e x ∂μX := by
    apply positive_integral_on_set μX S hS _ hI₁
    · filter_upwards [hWeight] with x hx
      change 0 ≤ sliceTargetFirst lodTargetSlice p q (treatedLogitDirection p ψ) x
      rw [hF]
      by_cases hxs : x ∈ S
      · simpa only [ψ,Set.indicator_of_mem hxs,mul_one] using hx.le
      · simp only [ψ,Set.indicator_of_notMem hxs,mul_zero,le_refl]
    · filter_upwards [hWeight] with x hx
      intro hxs
      change 0 < sliceTargetFirst lodTargetSlice p q (treatedLogitDirection p ψ) x
      simpa only [hF,ψ,Set.indicator_of_mem hxs,mul_one] using hx
  have hMixed : (∫ x,lodTargetMixedIntegrand p q (binaryPropensityDirection p) e x ∂μX) < 0 := by
    have hNeg : 0 < ∫ x,-lodTargetMixedIntegrand p q (binaryPropensityDirection p) e x ∂μX := by
      apply positive_integral_on_set μX S hS _ hI₂.neg
      · filter_upwards [hWeight] with x hx
        change 0 ≤ -lodTargetMixedIntegrand p q (binaryPropensityDirection p) (treatedLogitDirection p ψ) x
        rw [hM]
        by_cases hxs : x ∈ S
        · simpa only [ψ,Set.indicator_of_mem hxs,mul_one,neg_div,neg_neg] using (div_pos hx (propensity_pos p hPos x)).le
        · simp only [ψ,Set.indicator_of_notMem hxs,mul_zero,zero_div,neg_zero,le_refl]
      · filter_upwards [hWeight] with x hx
        intro hxs
        change 0 < -lodTargetMixedIntegrand p q (binaryPropensityDirection p) (treatedLogitDirection p ψ) x
        simpa only [hM,ψ,Set.indicator_of_mem hxs,mul_one,neg_div,neg_neg] using div_pos hx (propensity_pos p hPos x)
    rw [integral_neg] at hNeg
    linarith
  refine ⟨hFirst,hMixed,?_⟩
  rcases hSide with hUp | hDown
  · apply ne_of_gt
    apply positive_integral_on_set μX S hS _ hI₃
    · filter_upwards [hWeight] with x hx
      change 0 ≤ lodTargetMixedIntegrand p q (treatedLogitDirection p ψ) (treatedLogitDirection p ψ) x
      rw [hD]
      by_cases hxs : x ∈ S
      · have hg : 0 < 2*binaryArmMean p true x-1 := by linarith [hUp x hxs]
        simpa only [ψ,Set.indicator_of_mem hxs,one_pow,mul_one] using (mul_pos hx hg).le
      · simp only [ψ,Set.indicator_of_notMem hxs,zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]
    · filter_upwards [hWeight] with x hx
      intro hxs
      have hg : 0 < 2*binaryArmMean p true x-1 := by linarith [hUp x hxs]
      change 0 < lodTargetMixedIntegrand p q (treatedLogitDirection p ψ) (treatedLogitDirection p ψ) x
      simpa only [hD,ψ,Set.indicator_of_mem hxs,one_pow,mul_one] using mul_pos hx hg
  · have hNeg : 0 < ∫ x,-lodTargetMixedIntegrand p q e e x ∂μX := by
      apply positive_integral_on_set μX S hS _ hI₃.neg
      · filter_upwards [hWeight] with x hx
        change 0 ≤ -lodTargetMixedIntegrand p q (treatedLogitDirection p ψ) (treatedLogitDirection p ψ) x
        rw [hD]
        by_cases hxs : x ∈ S
        · have hg : 2*binaryArmMean p true x-1 < 0 := by linarith [hDown x hxs]
          have hm := mul_neg_of_pos_of_neg hx hg
          simpa only [ψ,Set.indicator_of_mem hxs,one_pow,mul_one,neg_nonneg] using hm.le
        · simp only [ψ,Set.indicator_of_notMem hxs,zero_pow (by decide : 2 ≠ 0),mul_zero,neg_zero,le_refl]
      · filter_upwards [hWeight] with x hx
        intro hxs
        have hg : 2*binaryArmMean p true x-1 < 0 := by linarith [hDown x hxs]
        have hm := mul_neg_of_pos_of_neg hx hg
        change 0 < -lodTargetMixedIntegrand p q (treatedLogitDirection p ψ) (treatedLogitDirection p ψ) x
        simpa only [hD,ψ,Set.indicator_of_mem hxs,one_pow,mul_one,neg_pos] using hm
    rw [integral_neg] at hNeg
    exact ne_of_lt (by linarith)


/-- Assume [the raw density represents the anchor law and lies pointwise between a positive lower bound and its upper bound (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb); [`r` is positive](hyp:hr); [the treated conditional mean differs from one half on a set of positive actual covariate probability (`Assumptions.LodNondegeneracy Phat phat`)](hyp:hNonzero); [`∀ PQ` belongs to `noShiftLocalModel (binaryLocalLaws μX phat r l u), χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap (fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P)) PQ.1 PQ.2`](hyp:hActual). Then [Proves the complete original same-tuple main-direction predicate, including actual mixed and diagonal curvature, for any target agreeing on the full original model](goal). -/
lemma concrete_main_directions_for_target {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat)
    (χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ)
    (hActual : ∀ PQ ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u),
      χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap
        (fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P)) PQ.1 PQ.2) :
    let Qhat := trainingMarginal Phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
    Assumptions.MainDirectionsWith μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat (binaryPresentation μX Phat phat) q phat (q Qhat)
      normG normK χ lodGammaSlice binaryAlphaSlice true true := by
  classical
  dsimp only
  let Qhat := trainingMarginal Phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let qhat := q Qhat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  let normG := ReferenceDirectionNormComponents.referenceDensityGauge
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
  let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P)
  have hl := hb.2.1
  have hPos : ∀ o,0 < phat o := fun o => hl.trans_le (hb.2.2.2 o).1
  obtain ⟨S,hS,hSMass,hSide⟩ := one_sided_set
    (Phat.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X)
    (binaryArmMean phat true) (arm_mean_measurable phat hb.1.1 true) hNonzero
  have hSRef := positive_reference_mass μX _ (covariate_absolute_continuity μX Phat phat hb.1) S hSMass
  let ψ : X → ℝ := S.indicator (fun _ => 1)
  have hψ : Measurable ψ := measurable_const.indicator hS
  have hψBound : ∀ x,|ψ x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ S <;>simp [ψ,hx]
  let d := binaryPropensityDirection phat
  let e := treatedLogitDirection phat ψ
  obtain ⟨ct,_hct,_hCap,hAt,hInv,hTwo,hMods,hRect,hRectRev⟩ :=
    concrete_profile_geometry μX Phat phat l u r hb hr ψ hψ hψBound
  have hD := hAt.2 d (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inl rfl)
  have hE := hAt.2 e (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff];exact Or.inr (Or.inl rfl))
  have hLoc := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model Phat Qhat phat phat qhat qhat normG normK d e r hD.1 hE.1 hRect
  obtain ⟨a,ha,hSeg⟩ := hLoc.1.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model Phat Qhat phat phat qhat qhat d r a ha.le hSeg
  obtain ⟨b,hb0,hSegE⟩ := hLoc.2.2
  have hRectEE := Case1GapComponents.regular_segment_diagonal_rectangle μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model Phat Qhat phat phat qhat qhat e r b hb0 hSegE
  have hRep := concrete_lod_target_slice_representation μX Phat phat hb.1 l u r hl
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := fun PQ hPQ => hPQ.2
  have hG := ReferenceDirectionNormComponents.gauge_isDirectionNorm
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
  have hK := ReferenceDirectionNormComponents.gauge_isDirectionNorm (μX.prod (Measure.count : Measure Bool))
  have hIM := target_second_integral μX l u hl model γ hRep χ hActual hNoShift phat qhat normG normK hG hK r
    Phat Qhat phat qhat hBase d e hLoc.1 hLoc.2 hRect
  have hIMRev := target_second_integral μX l u hl model γ hRep χ hActual hNoShift phat qhat normG normK hG hK r
    Phat Qhat phat qhat hBase e d hLoc.2 hLoc.1 hRectRev
  have hID := target_second_integral μX l u hl model γ hRep χ hActual hNoShift phat qhat normG normK hG hK r
    Phat Qhat phat qhat hBase e e hLoc.2 hLoc.2 hRectEE
  have hIF := target_first_integral μX l u hl model γ hRep χ hActual hNoShift phat qhat normG normK hG hK r
    Phat Qhat phat qhat hBase d e hLoc.1 hLoc.2 hRect
  have hCells := AteTargetRegularityComponents.binary_base_slice_bounds μX l u hl model Phat Qhat phat qhat hBase.1 rfl
  have hWeight : ∀ᵐ x ∂μX,0 < qhat (x,false)+qhat (x,true) := by
    filter_upwards [hCells] with x hx
    have hFalse := (hx.2 false).1
    have hTrue := (hx.2 true).1
    linarith
  have hNZ := profile_integrals_nonzero μX phat qhat hPos S hSRef hSide hWeight hIF.1 hIM.1 hID.1
  have hMixed : targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ d e ≠ 0 := by
    rw [hIM.2]
    exact ne_of_lt hNZ.2.1
  have hMixedRev : targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ e d ≠ 0 := by
    rw [hIMRev.2]
    have hEq : (∫ x,lodTargetMixedIntegrand phat qhat e d x ∂μX)=∫ x,lodTargetMixedIntegrand phat qhat d e x ∂μX :=
      integral_congr_ae (ae_of_all _ fun x => mixed_integrand_symm phat qhat e d x)
    rw [hEq]
    exact ne_of_lt hNZ.2.1
  refine ⟨d,e,e,d,e,ct,hAt,hInv,hTwo,⟨hMixed,hMixedRev⟩,⟨hE.1,hE.2,?_⟩,fun _ => hMods,fun _ => ?_⟩
  · rw [hIF.2]
    exact ne_of_gt hNZ.1
  · change targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Phat Qhat χ e e ≠ 0
    rw [hID.2]
    exact hNZ.2.2

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_lod_main_directions in LodMainDirectionComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [a represented binary anchor density with positive ordered pointwise lower and upper bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [the treated-arm mean differing from one half on a set of positive covariate-marginal probability (`Assumptions.LodNondegeneracy Phat phat`)](hyp:hNonzero). Then [The actual binary LOD model admits one tuple of finite feasible main directions with raw-nuisance invariance, both nonzero mixed target curvatures, a nonzero parametric target derivative, bounded centered modulation and nonzero designated diagonal target curvature](goal).

The original anchor and nondegeneracy assumptions imply the full original main-direction predicate for the actual LOD target.

The conclusion in notation is `have Qhat := trainingMarginal Phat; have q := applicationDensity (μX.prod Measure.count) fun x => True; have model := noShiftLocalModel (binaryLocalLaws μX phat r l u); have normG := ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod Measure.count).prod Measure.count); have normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod Measure.count); Assumptions.MainDirectionsWith μX Measure.count Measure.count (binarySliceClass l u) model Phat Qhat (binaryPresentation μX Phat phat) q phat (q Qhat) normG normK (fun P _Q => Definitions.LodTarget μX P) lodGammaSlice binaryAlphaSlice true true`. -/
lemma concrete_lod_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat) :
    let Qhat := trainingMarginal Phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
    Assumptions.MainDirectionsWith μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat (binaryPresentation μX Phat phat) q phat (q Qhat)
      normG normK (fun P _Q => Definitions.LodTarget μX P) lodGammaSlice binaryAlphaSlice true true := by
  exact concrete_main_directions_for_target μX Phat phat l u r hb hr hNonzero
    (fun P _Q => Definitions.LodTarget μX P) (concrete_lod_target_agreement μX Phat phat hb.1 l u r)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_integral_main_directions in LodMainDirectionComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [a represented binary anchor density with positive ordered pointwise lower and upper bounds (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb), and [positivity `0 < r`](hyp:hr), and [the treated-arm mean differing from one half on a set of positive covariate-marginal probability (`Assumptions.LodNondegeneracy Phat phat`)](hyp:hNonzero). Then [The same original assumptions imply the full original main-direction predicate for the integral target used by the general theorem](goal).

The conclusion in notation is `have Qhat := trainingMarginal Phat; have q := applicationDensity (μX.prod Measure.count) fun x => True; have model := noShiftLocalModel (binaryLocalLaws μX phat r l u); have normG := ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod Measure.count).prod Measure.count); have normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod Measure.count); have χ := Definitions.CsTargetFunctional armContrastMap fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P); Assumptions.MainDirectionsWith μX Measure.count Measure.count (binarySliceClass l u) model Phat Qhat (binaryPresentation μX Phat phat) q phat (q Qhat) normG normK χ lodGammaSlice binaryAlphaSlice true true`. -/
lemma concrete_integral_main_directions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat) :
    let Qhat := trainingMarginal Phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    let normK := ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))
    let χ := Definitions.CsTargetFunctional armContrastMap
      (fun P => Definitions.selectedGamma lodGammaSlice (binaryPresentation μX Phat phat P))
    Assumptions.MainDirectionsWith μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat (binaryPresentation μX Phat phat) q phat (q Qhat)
      normG normK χ lodGammaSlice binaryAlphaSlice true true := by
  exact concrete_main_directions_for_target μX Phat phat l u r hb hr hNonzero _ (fun _ _ => rfl)

end Papers.GeneralFunctional.LodMainDirectionComponents
