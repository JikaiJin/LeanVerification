module

public import Papers.GeneralFunctional.LinearRatioRegularityComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttNuisanceRegularityComponents

/-- Assume [the Boolean selector `target`](hyp:target). Then [Selects the fixed linear raw numerator map for the original regression or target-dependent auxiliary while retaining the target perturbation](goal). -/
noncomputable def numeratorMap {X : Type*} (target : Bool) :
    RawDirection (X × PUnit) (Bool × Bool) →ₗ[ℝ] (X × PUnit → ℝ) where
  toFun d := if target then d.2 else fun z => d.1 (z,(false,true))
  map_add' := by intro d e;cases target <;> rfl
  map_smul' := by intro a d;cases target <;> rfl

/-- Names [the fixed linear map that sums the two original control-arm outcome cells](goal). -/
noncomputable def controlMap {X : Type*} :
    RawDirection (X × PUnit) (Bool × Bool) →ₗ[ℝ] (X × PUnit → ℝ) where
  toFun d := fun z => d.1 (z,(false,false))+d.1 (z,(false,true))
  map_add' := by
    intro d e
    funext z
    change (d.1 (z,(false,false))+e.1 (z,(false,false)))+(d.1 (z,(false,true))+e.1 (z,(false,true))) =
      (d.1 (z,(false,false))+d.1 (z,(false,true)))+(e.1 (z,(false,false))+e.1 (z,(false,true)))
    ring
  map_smul' := by
    intro a d
    funext z
    change a*d.1 (z,(false,false))+a*d.1 (z,(false,true)) = a*(d.1 (z,(false,false))+d.1 (z,(false,true)))
    ring

/-- [Identifies the generic ratio with the exact original rawGamma function on both raw density inputs](goal). -/
lemma ratio_false_eq_gamma {X : Type*} :
    LinearRatioRegularityComponents.ratioValue (numeratorMap (X := X) false) controlMap = rawGamma attGammaSlice := by
  funext p q z
  change p (z,(false,true))/(p (z,(false,false))+p (z,(false,true))) = Definitions.selectedGamma attGammaSlice p z
  rw [AttScoreComponents.selected_gamma_formula]

/-- [Identifies the generic ratio with the exact original target-dependent rawAlpha function on both raw density inputs](goal). -/
lemma ratio_true_eq_alpha {X : Type*} :
    LinearRatioRegularityComponents.ratioValue (numeratorMap (X := X) true) controlMap = rawAlpha attAlphaSlice := by
  funext p q z
  change q z/(p (z,(false,false))+p (z,(false,true))) = Definitions.selectedAlpha attAlphaSlice p q z
  rw [AttScoreComponents.selected_alpha_formula]

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd); [for almost every `z` under `μX.prod Measure.count`, the bound `|q z| ≤ B`](hyp:hqB), [Derives positive control denominator and measurable bounded numerator coefficients from original admissible raw presentations and actual target density bounds](goal). -/
lemma base_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (target : Bool) (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B) :
    ∃ R : ℝ, 0 < R ∧ Measurable (numeratorMap target (p,q)) ∧ Measurable (controlMap (p,q)) ∧
      ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),
        2*l ≤ controlMap (p,q) z ∧ |numeratorMap target (p,q) z| ≤ R ∧ |controlMap (p,q) z| ≤ R := by
  let R := 1+4*|u|+|B|
  have hR : 0 < R := by dsimp only [R];positivity
  have hn : Measurable (numeratorMap target (p,q)) := by
    cases target
    · exact hAd.2.1.1.comp (measurable_id.prodMk measurable_const)
    · exact hAd.2.2.1.1
  have hm : Measurable (controlMap (p,q)) :=
    (hAd.2.1.1.comp (measurable_id.prodMk measurable_const)).add
      (hAd.2.1.1.comp (measurable_id.prodMk measurable_const))
  have hBounds := AttScoreComponents.candidate_control_marginal_bounds μX l u model P Q p q hAd
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure PUnit))).ae hAd.2.2.2
  refine ⟨R,hR,hn,hm,?_⟩
  filter_upwards [hBounds,hSlices,hqB] with z hz hs hqz
  have h01 := hs.1 (z.2,(false,true))
  change l ≤ p (z,(false,true)) ∧ p (z,(false,true)) ≤ u at h01
  have hM : 0 ≤ p (z,(false,false))+p (z,(false,true)) := by linarith [hz.1.1]
  refine ⟨hz.1.1,?_,?_⟩
  · cases target
    · change |p (z,(false,true))| ≤ R
      rw [abs_of_nonneg (hl.le.trans h01.1)]
      dsimp only [R]
      linarith [h01.2,le_abs_self u,abs_nonneg u,abs_nonneg B]
    · change |q z| ≤ R
      exact hqz.trans (by dsimp only [R];linarith [le_abs_self B,abs_nonneg u])
  · change |p (z,(false,false))+p (z,(false,true))| ≤ R
    rw [abs_of_nonneg hM]
    dsimp only [R]
    linarith [hz.1.2,le_abs_self u,abs_nonneg u,abs_nonneg B]

/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit)) normG normK d`)](hyp:hd). Then [Derives both joint and target numerator direction bounds from the original finite raw direction and norm traits without adding a direction-size restriction](goal).

The conclusion in notation is `∃ R, 0 < R ∧ Measurable ((AttNuisanceRegularityComponents.numeratorMap target) d) ∧ Measurable (AttNuisanceRegularityComponents.controlMap d) ∧ ∀ᵐ (z : X × PUnit.{u_2 + 1}) ∂μX.prod Measure.count, |(AttNuisanceRegularityComponents.numeratorMap target) d z| ≤ R ∧ |AttNuisanceRegularityComponents.controlMap d z| ≤ R`. -/
lemma direction_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (target : Bool)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d : RawDirection (X × PUnit) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d) :
    ∃ R : ℝ, 0 < R ∧ Measurable (numeratorMap target d) ∧ Measurable (controlMap d) ∧
      ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |numeratorMap target d z| ≤ R ∧ |controlMap d z| ≤ R := by
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure PUnit)
    (Measure.count : Measure (Bool × Bool)) normG normK hG hK d hd
  have hg := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) d.1 N hN hNorm.1
  have hk := Case1FeasibilityComponents.ae_abs_of_top_bound (μX.prod (Measure.count : Measure PUnit)) d.2 N hN hNorm.2
  have hgz := (Measure.ae_ae_of_ae_prod hg).mono fun _ h => Measure.ae_count_iff.mp h
  have hn : Measurable (numeratorMap target d) := by
    cases target
    · exact hd.1.comp (measurable_id.prodMk measurable_const)
    · exact hd.2.2.1
  have hm : Measurable (controlMap d) :=
    (hd.1.comp (measurable_id.prodMk measurable_const)).add (hd.1.comp (measurable_id.prodMk measurable_const))
  refine ⟨1+2*N,by positivity,hn,hm,?_⟩
  filter_upwards [hgz,hk] with z hgz hkz
  constructor
  · cases target
    · exact (hgz (false,true)).trans (by linarith)
    · exact hkz.trans (by linarith)
  · change |d.1 (z,(false,false))+d.1 (z,(false,true))| ≤ 1+2*N
    exact (abs_add_le _ _).trans (by linarith [hgz (false,false),hgz (false,true)])

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the almost-everywhere bounds `∀ᵐ (z : X × PUnit.{u_2 + 1}) ∂μX.prod Measure.count, |q z| ≤ B`](hyp:hqB); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{u_2 + 1}) × Bool × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{u_2 + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [the quantified membership requirements `∀ d ∈ S, FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hS). Then [Instantiates the complete original RawC2At ratio theorem on the original ATT numerator and denominator maps for every prescribed finite direction set and rectangle relation](goal).

In notation: `RawC2At (μX.prod Measure.count) (LinearRatioRegularityComponents.ratioValue (AttNuisanceRegularityComponents.numeratorMap target) AttNuisanceRegularityComponents.controlMap) p q S rel`. -/
lemma ratio_RawC2At {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (target : Bool) (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (S : Set (RawDirection (X × PUnit) (Bool × Bool)))
    (hS : ∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (rel : RawDirection (X × PUnit) (Bool × Bool) → RawDirection (X × PUnit) (Bool × Bool) → Prop) :
    RawC2At (μX.prod (Measure.count : Measure PUnit))
      (LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap) p q S rel := by
  obtain ⟨R,hR,hn,hm,hBase⟩ := base_coefficients μX target l u B hl model P Q p q hAd hqB
  exact LinearRatioRegularityComponents.raw_ratio_C2 (μX.prod (Measure.count : Measure PUnit))
    (numeratorMap target) controlMap p q (2*l) R (by positivity) hR hn hm hBase S
      (fun d hd => direction_coefficients μX target normG normK hG hK d (hS d hd)) rel

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [for almost every `z ∂μX.prod (Measure.count : Measure PUnit)`, `|q z|` is at most `B`](hyp:hqB); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit))`](hyp:hK); [for every `d ∈ S`, `d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit)) normG normK`](hyp:hS). Then [Proves both complete original ATT rawGamma and rawAlpha C2 predicates while retaining every original local and bilinear clause](goal). -/
lemma both_original_RawC2At {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (S : Set (RawDirection (X × PUnit) (Bool × Bool)))
    (hS : ∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (rel : RawDirection (X × PUnit) (Bool × Bool) → RawDirection (X × PUnit) (Bool × Bool) → Prop) :
    RawC2At (μX.prod (Measure.count : Measure PUnit)) (rawGamma attGammaSlice) p q S rel ∧
      RawC2At (μX.prod (Measure.count : Measure PUnit)) (rawAlpha attAlphaSlice) p q S rel := by
  have hg := ratio_RawC2At μX false l u B hl model P Q p q hAd hqB normG normK hG hK S hS rel
  have ha := ratio_RawC2At μX true l u B hl model P Q p q hAd hqB normG normK hG hK S hS rel
  rw [ratio_false_eq_gamma] at hg
  rw [ratio_true_eq_alpha] at ha
  exact ⟨hg,ha⟩

/-- With [strict positivity of `l`](hyp:hl); [for every `PQ ∈ model`, membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2)`](hyp:hAdAll); [for every `PQ ∈ model`, for almost every `z` under `μX.prod Measure.count`, the bound `|qSelected PQ.2 z| ≤ B`](hyp:hqB); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [Proves the exact original ATT NuisanceTwiceDifferentiable at every original regular base including arbitrary raw target density versions](goal). -/
lemma nuisances_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u B : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (pSelected : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → (X × PUnit) × (Bool × Bool) → ℝ)
    (qSelected : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2))
    (hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |qSelected PQ.2 z| ≤ B)
    (phatRaw : (X × PUnit) × (Bool × Bool) → ℝ) (qhatRaw : X × PUnit → ℝ)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK) (r : ℝ) :
    Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r attGammaSlice attAlphaSlice := by
  intro P Q p q hBase
  have hLaw := hAdAll (P,Q) hBase.1.1
  have hqeq : q =ᵐ[μX.prod (Measure.count : Measure PUnit)] qSelected Q :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hBase.1.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q (qSelected Q) hLaw.2.2.1)
  have hqRaw : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ B := by
    filter_upwards [hqeq,hqB (P,Q) hBase.1.1] with z heq hz
    rw [heq]
    exact hz
  exact both_original_RawC2At μX l u B hl model P Q p q hBase.1 hqRaw normG normK hG hK
    _ (fun _ hd => hd.1) _

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_att_nuisance_twice_differentiable in AttNuisanceRegularityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Phat phat`)](hyp:hAnchor); [positivity of `l`](hyp:hl); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{u_2 + 1}) × Bool × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{u_2 + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod absentReference).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod absentReference) normK`)](hyp:hK). Then [Derives the complete original nuisance C2 predicate for the full original ATT model,original anchor selectors and all original norm-admitted regularity domains](goal).

In notation: `have model := absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u) attTargetLaw; have p := absentPresentation μX Measure.count (fun x => True) Phat phat; have q := applicationDensity (μX.prod absentReference) fun x => True; Assumptions.NuisanceTwiceDifferentiable μX absentReference Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat))) normG normK rReg attGammaSlice attAlphaSlice`. -/
lemma concrete_att_nuisance_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (r l u rReg : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod absentReference).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod absentReference) normK) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r l u) attTargetLaw
    let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod absentReference) (fun _ => True)
    Assumptions.NuisanceTwiceDifferentiable μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
        normG normK rReg attGammaSlice attAlphaSlice := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r l u) attTargetLaw
  let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod absentReference) (fun _ => True)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX Phat phat hAnchor r l u hl PQ.1 PQ.2 hPQ
  have hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ u/l := by
    intro PQ hPQ
    filter_upwards [AttScoreComponents.full_model_target_bounds μX phat r l u hl PQ.1 PQ.2 hPQ] with z hz
    change |applicationDensity (μX.prod absentReference) (fun _ => True) PQ.2 z| ≤ u/l
    rw [abs_of_nonneg (by linarith [hz.1])]
    exact hz.2
  exact nuisances_twice_differentiable μX l u (u/l) hl model p q hAdAll hqB _ _ normG normK hG hK rReg

end Papers.GeneralFunctional.AttNuisanceRegularityComponents
