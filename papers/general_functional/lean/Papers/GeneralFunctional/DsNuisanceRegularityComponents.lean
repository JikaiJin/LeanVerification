module
public import Papers.GeneralFunctional.DsLawComponents
public import Papers.GeneralFunctional.RawFixedInputComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.DsNuisanceRegularityComponents

universe v

/-- Sums the two raw outcome cells as [a genuinely linear joint-density map](goal). -/
def binaryMarginalMap {Z : Type*} : (Z × Bool → ℝ) →ₗ[ℝ] (Z → ℝ) where
  toFun p := fun z => p (z,false)+p (z,true)
  map_add' := by
    intro p q
    funext z
    change (p (z,false)+q (z,false))+(p (z,true)+q (z,true))=(p (z,false)+p (z,true))+(q (z,false)+q (z,true))
    ring
  map_smul' := by
    intro a p
    funext z
    change a*p (z,false)+a*p (z,true)=a*(p (z,false)+p (z,true))
    ring

/-- Selects [the raw outcome-one joint density as a linear map of the original raw pair](goal). -/
def outcomeNumeratorMap {Z : Type*} : RawDirection Z Bool →ₗ[ℝ] (Z → ℝ) where
  toFun d := fun z => d.1 (z,true)
  map_add' := by intro d e;rfl
  map_smul' := by intro a d;rfl

/-- Assume [measurability of `p`](hyp:hp). Then [The raw binary marginal is measurable for every measurable joint version](goal).

The conclusion in notation is `Measurable (DsNuisanceRegularityComponents.binaryMarginalMap p)`. -/
lemma marginal_map_measurable {Z : Type*} [MeasurableSpace Z]
    (p : Z × Bool → ℝ) (hp : Measurable p) : Measurable (binaryMarginalMap p) :=
  (hp.comp (measurable_id.prodMk (measurable_const (a := false)))).add
    (hp.comp (measurable_id.prodMk (measurable_const (a := true))))

/-- [Identifies the original DS raw regression with the pure ratio of its exact linear joint numerator and marginal maps](goal). -/
lemma gamma_ratio_identity {X : Type*} :
    LinearRatioRegularityComponents.ratioValue (outcomeNumeratorMap (Z := X × PUnit.{v+1}))
      ((binaryMarginalMap (Z := X × PUnit.{v+1})).comp (LinearMap.fst ℝ ((X × PUnit.{v+1}) × Bool → ℝ) (X × PUnit.{v+1} → ℝ)))=
      rawGamma dsGammaSlice := by
  funext p q z
  rcases z with ⟨x,a⟩
  cases a
  rfl

/-- [Identifies the original DS auxiliary on BOTH raw inputs with its fixed signed numerator and joint marginal,including every raw null version](goal). -/
lemma alpha_constant_identity {X : Type*} (f₁ f₂ : X → ℝ) :
    rawAlpha (dsAlphaSlice f₁ f₂)=
      (fun (p : (X × PUnit.{v+1}) × Bool → ℝ) (_q : X × PUnit.{v+1} → ℝ) z =>
        (f₂ z.1-f₁ z.1)/binaryMarginalMap p z) := by
  funext p q z
  rcases z with ⟨x,a⟩
  cases a
  rfl

/-- With [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd), [Original raw admissibility yields joint cell bounds on one full covariate-reference set,without a global positivity upgrade](goal). -/
lemma admitted_binary_cells {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),∀ y : Bool,l ≤ p (z,y) ∧ p (z,y) ≤ u := by
  have hZ := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure PUnit.{v+1}))).ae hAd.2.2.2
  filter_upwards [hZ] with z hz
  intro y
  exact hz.1 (z.2,y)

/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure (Z × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure Z → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μ.prod Measure.count) normG`)](hyp:hG); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (μ.prod Measure.count) μ normG normK d`)](hyp:hd). Then [Genuine finite raw directions have measurable uniformly AE bounded joint numerator and marginal coefficients under the original reference](goal).

In notation: `∃ R, 0 < R ∧ Measurable (DsNuisanceRegularityComponents.outcomeNumeratorMap d) ∧ Measurable (DsNuisanceRegularityComponents.binaryMarginalMap d.1) ∧ ∀ᵐ (z : Z) ∂μ, |DsNuisanceRegularityComponents.outcomeNumeratorMap d z| ≤ R ∧ |DsNuisanceRegularityComponents.binaryMarginalMap d.1 z| ≤ R`. -/
lemma finite_direction_coefficients {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ]
    (normG : SignedMeasure (Z × Bool) → ℝ≥0∞) (normK : SignedMeasure Z → ℝ≥0∞)
    (hG : IsDirectionNorm (μ.prod (Measure.count : Measure Bool)) normG)
    (d : RawDirection Z Bool) (hd : FiniteRawDirection (μ.prod (Measure.count : Measure Bool)) μ normG normK d) :
    ∃ R : ℝ,0 < R ∧ Measurable (outcomeNumeratorMap d) ∧ Measurable (binaryMarginalMap d.1) ∧
      ∀ᵐ z ∂μ,|outcomeNumeratorMap d z| ≤ R ∧ |binaryMarginalMap d.1 z| ≤ R := by
  have hFinite : eLpNorm d.1 ⊤ (μ.prod (Measure.count : Measure Bool)) < ⊤ :=
    (hG.2.2.2.2 d.1 hd.2.1).trans_lt (ENNReal.add_lt_top.mp hd.2.2.2.2).1
  let N := (eLpNorm d.1 ⊤ (μ.prod (Measure.count : Measure Bool))).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hBound := EqdFeasibilityComponents.ae_abs_le_infty_toReal (μ.prod (Measure.count : Measure Bool)) d.1 hFinite
  refine ⟨1+2*N,by positivity,hd.1.comp (measurable_id.prodMk (measurable_const (a := true))),
    marginal_map_measurable d.1 hd.1,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hBound] with z hz
  have h0 := Measure.ae_count_iff.mp hz false
  have h1 := Measure.ae_count_iff.mp hz true
  change |d.1 (z,true)| ≤ 1+2*N ∧ |d.1 (z,false)+d.1 (z,true)| ≤ 1+2*N
  exact ⟨by linarith [h1],(abs_add_le _ _).trans (by linarith [h0,h1])⟩

/-- Assume [`l` is positive](hyp:hl); [`Cb` is nonnegative](hyp:hCb); [for almost every `z ∂μ`, for every `y : Bool`, `l` is at most `p (z,y)` and `p (z,y)` is at most `u`](hyp:hCells); [for every `z`, `|b z|` is at most `Cb`](hyp:hb). Then [Primitive AE cell bounds and a fixed signed coefficient give the exact base caps needed by both original nuisance ratios](goal). -/
lemma base_coefficient_bounds {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (p : Z × Bool → ℝ) (b : Z → ℝ) (l u Cb : ℝ)
    (hl : 0 < l) (hCb : 0 ≤ Cb)
    (hCells : ∀ᵐ z ∂μ,∀ y : Bool,l ≤ p (z,y) ∧ p (z,y) ≤ u)
    (hb : ∀ z,|b z| ≤ Cb) :
    let C := 1+2*|u|+Cb
    ∀ᵐ z ∂μ,2*l ≤ binaryMarginalMap p z ∧ |p (z,true)| ≤ C ∧
      |binaryMarginalMap p z| ≤ C ∧ |b z| ≤ C := by
  dsimp only
  filter_upwards [hCells] with z hz
  have h0 := hz false
  have h1 := hz true
  have ha0 : |p (z,false)| ≤ |u| := by rw [abs_of_nonneg (hl.le.trans h0.1)];exact h0.2.trans (le_abs_self u)
  have ha1 : |p (z,true)| ≤ |u| := by rw [abs_of_nonneg (hl.le.trans h1.1)];exact h1.2.trans (le_abs_self u)
  have hSum : |p (z,false)+p (z,true)| ≤ 2*|u| := (abs_add_le _ _).trans (by linarith)
  change 2*l ≤ p (z,false)+p (z,true) ∧ |p (z,true)| ≤ _ ∧ |p (z,false)+p (z,true)| ≤ _ ∧ |b z| ≤ _
  exact ⟨by linarith [h0.1,h1.1],by linarith [abs_nonneg u],by linarith,by linarith [hb z,abs_nonneg u]⟩

/-- Assume [`l` is positive](hyp:hl); [`f₁` is measurable](hyp:hf₁); [`f₂` is measurable](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))`](hyp:hG); [for every `d ∈ S`, `d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK`](hyp:hS). Then [Original DS raw admissibility and finite-direction coefficient bounds imply BOTH COMPLETE raw C2 predicates,with the actual input target law untouched](goal). -/
lemma raw_nuisance_C2_both {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (S : Set (RawDirection (X × PUnit.{v+1}) Bool))
    (hS : ∀ d ∈ S,FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (rel : RawDirection (X × PUnit.{v+1}) Bool → RawDirection (X × PUnit.{v+1}) Bool → Prop) :
    RawC2At (μX.prod (Measure.count : Measure PUnit.{v+1})) (rawGamma dsGammaSlice) p q S rel ∧
    RawC2At (μX.prod (Measure.count : Measure PUnit.{v+1})) (rawAlpha (dsAlphaSlice f₁ f₂)) p q S rel := by
  let μ := μX.prod (Measure.count : Measure PUnit.{v+1})
  let b : X × PUnit.{v+1} → ℝ := fun z => f₂ z.1-f₁ z.1
  let C := 1+2*|u|+2*CF
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hb : Measurable b := (hf₂.sub hf₁).comp measurable_fst
  have hbBound : ∀ z,|b z| ≤ 2*CF := fun z => (abs_sub _ _).trans (by linarith [(hKnown.2 z.1).1,(hKnown.2 z.1).2])
  have hCells := admitted_binary_cells μX l u model P Q p q hAd
  have hCoeff := base_coefficient_bounds μ p b l u (2*CF) hl (by linarith [hKnown.1]) hCells hbBound
  have hn : Measurable (fun z => p (z,true)) := hAd.2.1.1.comp (measurable_id.prodMk (measurable_const (a := true)))
  have hm := marginal_map_measurable p hAd.2.1.1
  let A := outcomeNumeratorMap (Z := X × PUnit.{v+1})
  let B := (binaryMarginalMap (Z := X × PUnit.{v+1})).comp (LinearMap.fst ℝ ((X × PUnit.{v+1}) × Bool → ℝ) (X × PUnit.{v+1} → ℝ))
  have hGamma := LinearRatioRegularityComponents.raw_ratio_C2 μ A B p q (2*l) C (by positivity) hC hn hm
    (hCoeff.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) S
    (fun d hd => finite_direction_coefficients μ normG normK hG d (hS d hd)) rel
  change RawC2At μ (LinearRatioRegularityComponents.ratioValue (outcomeNumeratorMap (Z := X × PUnit.{v+1}))
    ((binaryMarginalMap (Z := X × PUnit.{v+1})).comp (LinearMap.fst ℝ ((X × PUnit.{v+1}) × Bool → ℝ) (X × PUnit.{v+1} → ℝ)))) p q S rel at hGamma
  rw [gamma_ratio_identity] at hGamma
  constructor
  · exact hGamma
  · rw [alpha_constant_identity]
    apply RawFixedInputComponents.constant_numerator_raw_C2 μ binaryMarginalMap b p q (2*l) C (by positivity) hC hb hm
      (hCoeff.mono fun _ h => ⟨h.1,h.2.2.2,h.2.2.1⟩) S ?_ rel
    intro d hd
    obtain ⟨R,hR,_hNum,hDen,hBound⟩ := finite_direction_coefficients μ normG normK hG d (hS d hd)
    exact ⟨R,hR,hDen,hBound.mono fun _ h => h.2⟩

/-- With [strict positivity of `l`](hyp:hl); [measurability of `f₁`](hyp:hf₁); [measurability of `f₂`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG), [BOTH original nuisance twice-differentiability clauses hold at EVERY original DS regular base with its original finite local directions and rectangle relation](goal). -/
lemma nuisance_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (phat : (X × PUnit.{v+1}) × Bool → ℝ) (qhat : X × PUnit.{v+1} → ℝ)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG) (r : ℝ) :
    Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model phat qhat normG normK r dsGammaSlice (dsAlphaSlice f₁ f₂) := by
  intro P Q p q hBase
  exact raw_nuisance_C2_both μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1 normG normK hG _
    (fun d hd => hd.1) _

end Papers.GeneralFunctional.DsNuisanceRegularityComponents
