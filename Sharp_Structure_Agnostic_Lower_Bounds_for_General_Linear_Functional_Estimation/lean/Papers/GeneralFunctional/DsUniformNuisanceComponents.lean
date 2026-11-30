module
public import Papers.GeneralFunctional.DsRieszComponents
public import Papers.GeneralFunctional.LinearRatioUniformComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.DsUniformNuisanceComponents

/-- With [absolute continuity of `ν` with respect to `μ`](hyp:hAC); [measurability of `(A (p, b))`](hyp:hn); [measurability of `(B (p, b))`](hyp:hm); [measurability of `(A (RawFixedInputComponents.jointProjection d))`](hyp:ha); [measurability of `(B (RawFixedInputComponents.jointProjection d))`](hyp:hb); [strict positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [for almost every `z` under `μ`, the bound `l ≤ B (p, b) z` and the bound `|A (p, b) z| ≤ C` and the bound `|B (p, b) z| ≤ C`](hyp:hBase); [for almost every `z` under `μ`, the bound `|A (RawFixedInputComponents.jointProjection d) z| ≤ D` and the bound `|B (RawFixedInputComponents.jointProjection d) z| ≤ D`](hyp:hDir), [Freezing an arbitrary signed analytic input transports the pure first derivative bound while retaining the original physical raw direction](goal). -/
lemma fixed_first_bound {Z W : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,b))) (hm : Measurable (B (p,b)))
    (ha : Measurable (A (RawFixedInputComponents.jointProjection d)))
    (hb : Measurable (B (RawFixedInputComponents.jointProjection d)))
    (l C D : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,b) z ∧ |A (p,b) z| ≤ C ∧ |B (p,b) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A (RawFixedInputComponents.jointProjection d) z| ≤ D ∧ |B (RawFixedInputComponents.jointProjection d) z| ≤ D) :
    eLpNorm (l2First μ (RawFixedInputComponents.fixedSecondInput (LinearRatioRegularityComponents.ratioValue A B) b) p q d) ⊤ ν ≤
      ENNReal.ofReal ((2*C/l^2)*D) := by
  have h := LinearRatioUniformComponents.first_bound μ ν hAC A B p b (RawFixedInputComponents.jointProjection d)
    hn hm ha hb l C D hl hC hD hBase hDir
  simpa only [l2First,RawFixedInputComponents.fixed_nuisance_first] using h

/-- Assume [absolute continuity of the indicated measures (`ν.AbsolutelyContinuous μ`)](hyp:hAC); [measurability (`Measurable (A (p, b))`)](hyp:hn); [measurability (`Measurable (B (p, b))`)](hyp:hm); [measurability (`Measurable (A (RawFixedInputComponents.jointProjection d))`)](hyp:had); [measurability (`Measurable (B (RawFixedInputComponents.jointProjection d))`)](hyp:hbd); [measurability (`Measurable (A (RawFixedInputComponents.jointProjection e))`)](hyp:hae); [measurability (`Measurable (B (RawFixedInputComponents.jointProjection e))`)](hyp:hbe); [positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [nonnegativity of `E`](hyp:hE); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, l ≤ B (p, b) z ∧ |A (p, b) z| ≤ C ∧ |B (p, b) z| ≤ C`](hyp:hBase); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |A (RawFixedInputComponents.jointProjection d) z| ≤ D ∧ |B (RawFixedInputComponents.jointProjection d) z| ≤ D`](hyp:hDir); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |A (RawFixedInputComponents.jointProjection e) z| ≤ E ∧ |B (RawFixedInputComponents.jointProjection e) z| ≤ E`](hyp:hComp). Then [Freezing the analytic input transports the exact mixed derivative bound with both original direction factors](goal).

In notation: `eLpNorm (l2Second μ (RawFixedInputComponents.fixedSecondInput (LinearRatioRegularityComponents.ratioValue A B) b) p q d e) ⊤ ν ≤ ENNReal.ofReal (4 * C / l ^ 3 * D * E)`. -/
lemma fixed_second_bound {Z W : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,b))) (hm : Measurable (B (p,b)))
    (had : Measurable (A (RawFixedInputComponents.jointProjection d))) (hbd : Measurable (B (RawFixedInputComponents.jointProjection d)))
    (hae : Measurable (A (RawFixedInputComponents.jointProjection e))) (hbe : Measurable (B (RawFixedInputComponents.jointProjection e)))
    (l C D E : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,b) z ∧ |A (p,b) z| ≤ C ∧ |B (p,b) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A (RawFixedInputComponents.jointProjection d) z| ≤ D ∧ |B (RawFixedInputComponents.jointProjection d) z| ≤ D)
    (hComp : ∀ᵐ z ∂μ,|A (RawFixedInputComponents.jointProjection e) z| ≤ E ∧ |B (RawFixedInputComponents.jointProjection e) z| ≤ E) :
    eLpNorm (l2Second μ (RawFixedInputComponents.fixedSecondInput (LinearRatioRegularityComponents.ratioValue A B) b) p q d e) ⊤ ν ≤
      ENNReal.ofReal ((4*C/l^3)*D*E) := by
  have h := LinearRatioUniformComponents.second_bound μ ν hAC A B p b (RawFixedInputComponents.jointProjection d) (RawFixedInputComponents.jointProjection e)
    hn hm had hbd hae hbe l C D E hl hC hD hE hBase hDir hComp
  simpa only [l2Second,RawFixedInputComponents.fixed_nuisance_second] using h

/-- Assume [absolute continuity `(ν : Measure Z) ≪ μ`](hyp:hAC), and [measurability of `(A (p,b))`](hyp:hn), and [measurability of `(B (p,b))`](hyp:hm), and [measurability of `(A (RawFixedInputComponents.jointProjection d))`](hyp:ha), and [measurability of `(B (RawFixedInputComponents.jointProjection d))`](hyp:hb), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ D`](hyp:hD), and [the almost-everywhere bounds `∀ᵐ z ∂μ,l ≤ B (p,b) z ∧ |A (p,b) z| ≤ C ∧ |B (p,b) z| ≤ C`](hyp:hBase), and [the almost-everywhere bounds `∀ᵐ z ∂μ,|A (RawFixedInputComponents.jointProjection d) z| ≤ D ∧ |B (RawFixedInputComponents.jointProjection d) z| ≤ D`](hyp:hDir), and [the almost-everywhere bounds `∀ᵐ z ∂μ,l ≤ B (p,b) z+t*B (RawFixedInputComponents.jointProjection d) z`](hyp:hStep). Then [The exact frozen-input Taylor remainder obeys the pure bound for both time signs whenever the endpoint denominator is positive](goal).

The conclusion in notation is `have η := RawFixedInputComponents.fixedSecondInput (LinearRatioRegularityComponents.ratioValue A B) b; eLpNorm (fun z => η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - η p q z - t * l2First μ η p q d z) 2 ↑ν ≤ ENNReal.ofReal (4 * C / l ^ 3 * t ^ 2 * D ^ 2)`. -/
lemma fixed_taylor_bound {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (ν : ProbabilityMeasure Z) (hAC : (ν : Measure Z) ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,b))) (hm : Measurable (B (p,b)))
    (ha : Measurable (A (RawFixedInputComponents.jointProjection d))) (hb : Measurable (B (RawFixedInputComponents.jointProjection d)))
    (l C D t : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,b) z ∧ |A (p,b) z| ≤ C ∧ |B (p,b) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A (RawFixedInputComponents.jointProjection d) z| ≤ D ∧ |B (RawFixedInputComponents.jointProjection d) z| ≤ D)
    (hStep : ∀ᵐ z ∂μ,l ≤ B (p,b) z+t*B (RawFixedInputComponents.jointProjection d) z) :
    let η := RawFixedInputComponents.fixedSecondInput (LinearRatioRegularityComponents.ratioValue A B) b
    eLpNorm (fun z => η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      η p q z-t*l2First μ η p q d z) 2 (ν : Measure Z) ≤ ENNReal.ofReal ((4*C/l^3)*t^2*D^2) := by
  dsimp only
  have h := LinearRatioUniformComponents.taylor_bound μ ν hAC A B p b (RawFixedInputComponents.jointProjection d)
    hn hm ha hb l C D t hl hC hD hBase hDir hStep
  have hFixed : Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t=b := by
    funext z
    simp [Definitions.affineDensity,RawFixedInputComponents.jointProjection]
  have hFirst : (RawFixedInputComponents.jointProjection d).1=d.1 := rfl
  simpa only [l2First,RawFixedInputComponents.fixed_nuisance_first,
    RawFixedInputComponents.fixedSecondInput,hFixed,hFirst] using h

/-- Assume [`ν` is absolutely continuous with respect to `μ`](hyp:hAC); [`(A (p,b))` is measurable](hyp:hn); [`(B (p,b))` is measurable](hyp:hm); [`(A (RawFixedInputComponents.jointProjection d))` is measurable](hyp:had); [`(B (RawFixedInputComponents.jointProjection d))` is measurable](hyp:hbd); [`(A (RawFixedInputComponents.jointProjection e))` is measurable](hyp:hae); [`(B (RawFixedInputComponents.jointProjection e))` is measurable](hyp:hbe); [`l` is positive](hyp:hl); [`C` is nonnegative](hyp:hC); [`D` is nonnegative](hyp:hD); [`E` is nonnegative](hyp:hE); [for almost every `z ∂μ`, `l` is at most `B (p,b) z` and `|A (p,b) z|` is at most `C` and `|B (p,b) z|` is at most `C`](hyp:hBase); [for almost every `z ∂μ`, `|A (RawFixedInputComponents.jointProjection d) z|` is at most `D` and `|B (RawFixedInputComponents.jointProjection d) z|` is at most `D`](hyp:hDir); [for almost every `z ∂μ`, `|A (RawFixedInputComponents.jointProjection e) z|` is at most `E` and `|B (RawFixedInputComponents.jointProjection e) z|` is at most `E`](hyp:hComp); [for almost every `z ∂μ`, `l` is at most `B (Definitions.affineDensity p (RawFixedInputComponents.jointProjection d).1 t, Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t) z` and `|A (Definitions.affineDensity p (RawFixedInputComponents.jointProjection d).1 t,Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t) z|` is at most `C` and `|B (Definitions.affineDensity p (RawFixedInputComponents.jointProjection d).1 t,Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t) z|` is at most `C`](hyp:hStep). Then [The exact frozen-input first derivative change obeys the original time and two-direction bound under any dominated measure](goal). -/
lemma fixed_first_change_bound {Z W : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,b))) (hm : Measurable (B (p,b)))
    (had : Measurable (A (RawFixedInputComponents.jointProjection d))) (hbd : Measurable (B (RawFixedInputComponents.jointProjection d)))
    (hae : Measurable (A (RawFixedInputComponents.jointProjection e))) (hbe : Measurable (B (RawFixedInputComponents.jointProjection e)))
    (l C D E t : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,b) z ∧ |A (p,b) z| ≤ C ∧ |B (p,b) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ,|A (RawFixedInputComponents.jointProjection d) z| ≤ D ∧ |B (RawFixedInputComponents.jointProjection d) z| ≤ D)
    (hComp : ∀ᵐ z ∂μ,|A (RawFixedInputComponents.jointProjection e) z| ≤ E ∧ |B (RawFixedInputComponents.jointProjection e) z| ≤ E)
    (hStep : ∀ᵐ z ∂μ,l ≤ B (Definitions.affineDensity p (RawFixedInputComponents.jointProjection d).1 t,
        Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t) z ∧
      |A (Definitions.affineDensity p (RawFixedInputComponents.jointProjection d).1 t,Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t) z| ≤ C ∧
      |B (Definitions.affineDensity p (RawFixedInputComponents.jointProjection d).1 t,Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t) z| ≤ C) :
    let η := RawFixedInputComponents.fixedSecondInput (LinearRatioRegularityComponents.ratioValue A B) b
    eLpNorm (fun z => l2First μ η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
      l2First μ η p q e z) ⊤ ν ≤ ENNReal.ofReal ((2/l^2+2*C^2/l^4)*E*(|t| *D)) := by
  dsimp only
  have h := LinearRatioUniformComponents.first_change_bound μ ν hAC A B p b (RawFixedInputComponents.jointProjection d) (RawFixedInputComponents.jointProjection e)
    hn hm had hbd hae hbe l C D E t hl hC hD hE hBase hDir hComp hStep
  have hFixed : Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t=b := by
    funext z
    simp [Definitions.affineDensity,RawFixedInputComponents.jointProjection]
  have hFirst : (RawFixedInputComponents.jointProjection d).1=d.1 := rfl
  simpa only [l2First,RawFixedInputComponents.fixed_nuisance_first,hFixed,hFirst] using h

/-- For [the Boolean parameter `target`](hyp:target), [Selects either the binary outcome numerator or the second analytic function as a genuinely linear raw-pair map](goal). -/
def numeratorMap {Z : Type*} (target : Bool) : RawDirection Z Bool →ₗ[ℝ] (Z → ℝ) :=
  if target then LinearMap.snd ℝ (Z × Bool → ℝ) (Z → ℝ) else DsNuisanceRegularityComponents.outcomeNumeratorMap

/-- Sums both binary joint-density cells as [a genuinely linear map independent of the physical second input](goal). -/
def marginalMap {Z : Type*} : RawDirection Z Bool →ₗ[ℝ] (Z → ℝ) :=
  DsNuisanceRegularityComponents.binaryMarginalMap.comp (LinearMap.fst ℝ (Z × Bool → ℝ) (Z → ℝ))

/-- [Identifies the original DS regression exactly with its raw linear numerator and marginal ratio](goal). -/
lemma gamma_identity {X : Type*} :
    LinearRatioRegularityComponents.ratioValue (numeratorMap (Z := X × PUnit) false) marginalMap = rawGamma dsGammaSlice :=
  DsNuisanceRegularityComponents.gamma_ratio_identity

/-- [Identifies the original DS auxiliary exactly with the ratio whose signed known-density numerator is analytically frozen](goal). -/
lemma alpha_fixed_identity {X : Type*} (f₁ f₂ : X → ℝ) :
    RawFixedInputComponents.fixedSecondInput
      (LinearRatioRegularityComponents.ratioValue (numeratorMap (Z := X × PUnit) true) marginalMap)
      (fun z => f₂ z.1-f₁ z.1) = rawAlpha (dsAlphaSlice f₁ f₂) := by
  rw [DsNuisanceRegularityComponents.alpha_constant_identity]
  rfl

/-- Assume [positivity of `l`](hyp:hl); [measurability (`Measurable f₁`)](hyp:hf₁); [measurability (`Measurable f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{u_2 + 1}) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{u_2 + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd). Then [Original DS admissibility and finite direction norms give base-only caps and homogeneous direction caps,including zero directions and raw null versions](goal). -/
lemma separate_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (target : Bool) (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × Bool)) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × Bool → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d : RawDirection (X × PUnit) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d) :
    let b : X × PUnit → ℝ := fun z => f₂ z.1-f₁ z.1
    let qt := if target then b else q
    let dt := if target then RawFixedInputComponents.jointProjection d else d
    let C := 1+2*|u|+2*CF
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
    Measurable (numeratorMap target (p,qt)) ∧ Measurable (marginalMap (p,qt)) ∧
    Measurable (numeratorMap target dt) ∧ Measurable (marginalMap dt) ∧
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),2*l ≤ marginalMap (p,qt) z ∧
      |numeratorMap target (p,qt) z| ≤ C ∧ |marginalMap (p,qt) z| ≤ C ∧
      |numeratorMap target dt z| ≤ 2*N ∧ |marginalMap dt z| ≤ 2*N := by
  dsimp only
  let b : X × PUnit → ℝ := fun z => f₂ z.1-f₁ z.1
  let C := 1+2*|u|+2*CF
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
  have hCF : 0 < CF := hKnown.1
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hbM : Measurable b := (hf₂.sub hf₁).comp measurable_fst
  have hbB : ∀ z,|b z| ≤ 2*CF := fun z => (abs_sub _ _).trans (by linarith [(hKnown.2 z.1).1,(hKnown.2 z.1).2])
  have hBase := DsNuisanceRegularityComponents.base_coefficient_bounds _ p b l u (2*CF) hl (by positivity)
    (DsNuisanceRegularityComponents.admitted_binary_cells μX l u model P Q p q hAd) hbB
  have hn : Measurable (fun z : X × PUnit => p (z,true)) := hAd.2.1.1.comp (measurable_id.prodMk measurable_const)
  have hm := DsNuisanceRegularityComponents.marginal_map_measurable p hAd.2.1.1
  have ha : Measurable (fun z : X × PUnit => d.1 (z,true)) := hd.1.comp (measurable_id.prodMk measurable_const)
  have hdM := DsNuisanceRegularityComponents.marginal_map_measurable d.1 hd.1
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure PUnit)
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hg := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) d.1 N hN hNorm.1
  have hgz := (Measure.ae_ae_of_ae_prod hg).mono fun _ h => Measure.ae_count_iff.mp h
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases target
    · exact hn
    · exact hbM
  · cases target <;> exact hm
  · cases target
    · exact ha
    · exact measurable_const
  · cases target <;> exact hdM
  · filter_upwards [hBase,hgz] with z hz hdg
    have hSum : |d.1 (z,false)+d.1 (z,true)| ≤ 2*N :=
      (abs_add_le _ _).trans (by linarith [hdg false,hdg true])
    cases target
    · exact ⟨hz.1,hz.2.1,hz.2.2.1,(hdg true).trans (by linarith),hSum⟩
    · refine ⟨hz.1,hz.2.2.2,hz.2.2.1,?_,hSum⟩
      change |(0 : ℝ)| ≤ 2*N
      simp only [abs_zero]
      positivity
/-- Assume [positivity of `l`](hyp:hl); [measurability (`Measurable f₁`)](hyp:hf₁); [measurability (`Measurable f₂`)](hyp:hf₂); [the known covariate-shift density bounds (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{u_2 + 1}) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{u_2 + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [absolute continuity of the indicated measures (`ν.AbsolutelyContinuous (μX.prod Measure.count)`)](hyp:hAC). Then [Bounds the sum of both original DS first derivative norms under any dominated measure with one original direction factor](goal).

In notation: `have C := 1 + 2 * |u| + 2 * CF; have N := rawDirectionNorm μX Measure.count Measure.count normG normK d; eLpNorm (l2First (μX.prod Measure.count) (rawGamma dsGammaSlice) p q d) ⊤ ν + eLpNorm (l2First (μX.prod Measure.count) (rawAlpha (dsAlphaSlice f₁ f₂)) p q d) ⊤ ν ≤ ENNReal.ofReal (8 * C / (2 * l) ^ 2 * N)`. -/
lemma first_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × Bool)) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × Bool → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d : RawDirection (X × PUnit) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (ν : Measure (X × PUnit)) (hAC : ν ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+2*|u|+2*CF
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
    eLpNorm (l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma dsGammaSlice) p q d) ⊤ ν+
      eLpNorm (l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha (dsAlphaSlice f₁ f₂)) p q d) ⊤ ν ≤
        ENNReal.ofReal ((8*C/(2*l)^2)*N) := by
  dsimp only
  let b : X × PUnit → ℝ := fun z => f₂ z.1-f₁ z.1
  let C := 1+2*|u|+2*CF
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hOne (target : Bool) : eLpNorm (l2First (μX.prod (Measure.count : Measure PUnit)) (if target then rawAlpha (dsAlphaSlice f₁ f₂) else rawGamma dsGammaSlice) p q d) ⊤ ν ≤ ENNReal.ofReal ((4*C/(2*l)^2)*N) := by
    obtain ⟨hn,hm,ha,hb,hc⟩ := separate_coefficients μX target l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d hd
    cases target
    · have h := LinearRatioUniformComponents.first_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap false) marginalMap p q d hn hm ha hb (2*l) C (2*N) (by positivity) hC.le (by positivity)
        (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hc.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩)
      rw [gamma_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
    · have h := fixed_first_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap true) marginalMap b p q d hn hm ha hb (2*l) C (2*N) (by positivity) hC.le (by positivity)
        (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hc.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩)
      rw [alpha_fixed_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hγ := hOne false
  have hα := hOne true
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring


/-- Assume [`l` is positive](hyp:hl); [`f₁` is measurable](hyp:hf₁); [`f₂` is measurable](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit)) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit)) normG normK`](hyp:he); [`ν` is absolutely continuous with respect to `μX.prod (Measure.count : Measure PUnit)`](hyp:hAC). Then [Bounds the sum of both original DS mixed derivative norms with the product of both original direction factors](goal). -/
lemma second_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × Bool)) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × Bool → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d e : RawDirection (X × PUnit) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit)) normG normK e)
    (ν : Measure (X × PUnit)) (hAC : ν ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+2*|u|+2*CF
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK e
    eLpNorm (l2Second (μX.prod (Measure.count : Measure PUnit)) (rawGamma dsGammaSlice) p q d e) ⊤ ν+
      eLpNorm (l2Second (μX.prod (Measure.count : Measure PUnit)) (rawAlpha (dsAlphaSlice f₁ f₂)) p q d e) ⊤ ν ≤
        ENNReal.ofReal ((32*C/(2*l)^3)*Nd*Ne) := by
  dsimp only
  let b : X × PUnit → ℝ := fun z => f₂ z.1-f₁ z.1
  let C := 1+2*|u|+2*CF
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK e
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hOne (target : Bool) : eLpNorm (l2Second (μX.prod (Measure.count : Measure PUnit)) (if target then rawAlpha (dsAlphaSlice f₁ f₂) else rawGamma dsGammaSlice) p q d e) ⊤ ν ≤ ENNReal.ofReal ((16*C/(2*l)^3)*Nd*Ne) := by
    obtain ⟨hn,hm,had,hbd,hcd⟩ := separate_coefficients μX target l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d hd
    obtain ⟨_hn,_hm,hae,hbe,hce⟩ := separate_coefficients μX target l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK e he
    cases target
    · have h := LinearRatioUniformComponents.second_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap false) marginalMap p q d e hn hm had hbd hae hbe (2*l) C (2*Nd) (2*Ne)
        (by positivity) hC.le (by positivity) (by positivity) (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hcd.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (hce.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩)
      rw [gamma_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
    · have h := fixed_second_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap true) marginalMap b p q d e hn hm had hbd hae hbe (2*l) C (2*Nd) (2*Ne)
        (by positivity) hC.le (by positivity) (by positivity) (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hcd.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (hce.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩)
      rw [alpha_fixed_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hγ := hOne false
  have hα := hOne true
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring


/-- Assume [positivity `0 < l`](hyp:hl), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit)) normG normK d`)](hyp:hd), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt), and [absolute continuity `(ν : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit)`](hyp:hAC). Then [Bounds the sum of both original DS Taylor remainders under a dominated probability law for every admitted endpoint and both time signs](goal).

The conclusion in notation is `have C := 1 + 2 * |u| + 2 * CF; have N := rawDirectionNorm μX Measure.count Measure.count normG normK d; eLpNorm (fun z => rawGamma dsGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawGamma dsGammaSlice p q z - t * l2First (μX.prod Measure.count) (rawGamma dsGammaSlice) p q d z) 2 ↑ν + eLpNorm (fun z => rawAlpha (dsAlphaSlice f₁ f₂) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawAlpha (dsAlphaSlice f₁ f₂) p q z - t * l2First (μX.prod Measure.count) (rawAlpha (dsAlphaSlice f₁ f₂)) p q d z) 2 ↑ν ≤ ENNReal.ofReal (32 * C / (2 * l) ^ 3 * t ^ 2 * N ^ 2)`. -/
lemma taylor_remainder_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × Bool)) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × Bool → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d : RawDirection (X × PUnit) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (Pt : ProbabilityMeasure ((X × PUnit) × Bool)) (Qt : ProbabilityMeasure (X × PUnit)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (ν : ProbabilityMeasure (X × PUnit)) (hAC : (ν : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+2*|u|+2*CF
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
    eLpNorm (fun z => rawGamma dsGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma dsGammaSlice p q z-t*l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma dsGammaSlice) p q d z)
      2 (ν : Measure (X × PUnit))+
    eLpNorm (fun z => rawAlpha (dsAlphaSlice f₁ f₂) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawAlpha (dsAlphaSlice f₁ f₂) p q z-t*l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha (dsAlphaSlice f₁ f₂)) p q d z)
      2 (ν : Measure (X × PUnit)) ≤ ENNReal.ofReal ((32*C/(2*l)^3)*t^2*N^2) := by
  dsimp only
  let b : X × PUnit → ℝ := fun z => f₂ z.1-f₁ z.1
  let C := 1+2*|u|+2*CF
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hEndpoint := (DsRieszComponents.candidate_marginal_data μX l u model Pt Qt
    (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hAt).2
  have hDen : ∀ᵐ z ∂(μX.prod (Measure.count : Measure PUnit)),2*l ≤ marginalMap (p,q) z+t*marginalMap d z := by
    filter_upwards [hEndpoint] with z hz
    have hh : 2*l ≤ marginalMap (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z := hz.1
    rw [LinearRatioUniformComponents.map_affine] at hh
    exact hh
  have hOne (target : Bool) : eLpNorm (fun z => (if target then rawAlpha (dsAlphaSlice f₁ f₂) else rawGamma dsGammaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
        (if target then rawAlpha (dsAlphaSlice f₁ f₂) else rawGamma dsGammaSlice) p q z-t*l2First (μX.prod (Measure.count : Measure PUnit)) (if target then rawAlpha (dsAlphaSlice f₁ f₂) else rawGamma dsGammaSlice) p q d z) 2 (ν : Measure (X × PUnit)) ≤ ENNReal.ofReal ((16*C/(2*l)^3)*t^2*N^2) := by
    obtain ⟨hn,hm,ha,hb,hc⟩ := separate_coefficients μX target l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d hd
    cases target
    · have h := LinearRatioUniformComponents.taylor_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap false) marginalMap p q d hn hm ha hb (2*l) C (2*N) t (by positivity) hC.le (by positivity)
        (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hc.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) hDen
      rw [gamma_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
    · have h := fixed_taylor_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap true) marginalMap b p q d hn hm ha hb (2*l) C (2*N) t (by positivity) hC.le (by positivity)
        (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hc.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) hDen
      rw [alpha_fixed_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hγ := hOne false
  have hα := hOne true
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring


/-- Assume [positivity `0 < l`](hyp:hl), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit)) normG normK e`)](hyp:he), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt), and [absolute continuity `ν ≪ μX.prod (Measure.count : Measure PUnit)`](hyp:hAC). Then [Bounds the original maximum of both DS first derivative changes with the time factor and both original direction factors](goal).

The conclusion in notation is `have C := 1 + 2 * |u| + 2 * CF; have K := 2 / (2 * l) ^ 2 + 2 * C ^ 2 / (2 * l) ^ 4; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; max (eLpNorm (fun z => l2First (μX.prod Measure.count) (rawGamma dsGammaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod Measure.count) (rawGamma dsGammaSlice) p q e z) ⊤ ν) (eLpNorm (fun z => l2First (μX.prod Measure.count) (rawAlpha (dsAlphaSlice f₁ f₂)) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod Measure.count) (rawAlpha (dsAlphaSlice f₁ f₂)) p q e z) ⊤ ν) ≤ ENNReal.ofReal (4 * K * |t| * Nd * Ne)`. -/
lemma first_derivative_change_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × Bool)) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × Bool → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d e : RawDirection (X × PUnit) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit)) normG normK e)
    (Pt : ProbabilityMeasure ((X × PUnit) × Bool)) (Qt : ProbabilityMeasure (X × PUnit)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (ν : Measure (X × PUnit)) (hAC : ν ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+2*|u|+2*CF
    let K := 2/(2*l)^2+2*C^2/(2*l)^4
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK e
    max (eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma dsGammaSlice)
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
      l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma dsGammaSlice) p q e z) ⊤ ν)
      (eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha (dsAlphaSlice f₁ f₂))
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
      l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha (dsAlphaSlice f₁ f₂)) p q e z) ⊤ ν) ≤
        ENNReal.ofReal ((4*K)*|t| *Nd*Ne) := by
  dsimp only
  let b : X × PUnit → ℝ := fun z => f₂ z.1-f₁ z.1
  let C := 1+2*|u|+2*CF
  let K := 2/(2*l)^2+2*C^2/(2*l)^4
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool) normG normK e
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hOne (target : Bool) : eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure PUnit)) (if target then rawAlpha (dsAlphaSlice f₁ f₂) else rawGamma dsGammaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
        l2First (μX.prod (Measure.count : Measure PUnit)) (if target then rawAlpha (dsAlphaSlice f₁ f₂) else rawGamma dsGammaSlice) p q e z) ⊤ ν ≤ ENNReal.ofReal ((4*K)*|t| *Nd*Ne) := by
    obtain ⟨hn,hm,had,hbd,hcd⟩ := separate_coefficients μX target l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d hd
    obtain ⟨_hn,_hm,hae,hbe,hce⟩ := separate_coefficients μX target l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK e he
    obtain ⟨_hnt,_hmt,_haet,_hbet,hct⟩ := separate_coefficients μX target l u CF hl f₁ f₂ hf₁ hf₂ hKnown model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hAt normG normK hG hK e he
    cases target
    · have h := LinearRatioUniformComponents.first_change_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap false) marginalMap p q d e hn hm had hbd hae hbe (2*l) C (2*Nd) (2*Ne) t
        (by positivity) hC.le (by positivity) (by positivity) (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hcd.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (hce.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (hct.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
      rw [gamma_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [K];ring))
    · have hFixed : Definitions.affineDensity b (RawFixedInputComponents.jointProjection d).2 t=b := by
        funext z
        simp [Definitions.affineDensity,RawFixedInputComponents.jointProjection]
      have hFirst : (RawFixedInputComponents.jointProjection d).1=d.1 := rfl
      have h := fixed_first_change_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC (numeratorMap true) marginalMap b p q d e hn hm had hbd hae hbe (2*l) C (2*Nd) (2*Ne) t
        (by positivity) hC.le (by positivity) (by positivity) (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hcd.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (hce.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (by simpa only [hFixed,hFirst] using (hct.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩))
      rw [alpha_fixed_identity] at h
      exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [K];ring))
  have hγ := hOne false
  have hα := hOne true
  exact max_le hγ hα


/-- With [strict positivity of `l`](hyp:hl); [measurability of `f₁`](hyp:hf₁); [measurability of `f₂`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown); [`phatRaw` representing the density of `Phat` relative to `((μX.prod Measure.count).prod Measure.count)`](hyp:hAnchor); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [Chooses one positive pair of constants above any requested floor before all radii and windows,proving all four original DS nuisance predicates under the actual fixed anchor marginal](goal). -/
lemma uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit) × Bool) × ProbabilityMeasure (X × PUnit)))
    (Phat : ProbabilityMeasure ((X × PUnit) × Bool))
    (phatRaw : (X × PUnit) × Bool → ℝ) (qhatRaw : X × PUnit → ℝ)
    (hAnchor : RepresentsDensity ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) Phat phatRaw)
    (normG : SignedMeasure ((X × PUnit) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK) (floor : ℝ) :
    ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧ floor ≤ min L₁ L₂ ∧ ∀ r ct : ℝ,
      Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r dsGammaSlice (dsAlphaSlice f₁ f₂) ∧
      Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r dsGammaSlice (dsAlphaSlice f₁ f₂) L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r ct dsGammaSlice (dsAlphaSlice f₁ f₂) L₂ ∧
      Assumptions.FirstDerivativeChanges μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r ct dsGammaSlice (dsAlphaSlice f₁ f₂) L₁ := by
  let C := 1+2*|u|+2*CF
  let F₁ := 8*C/(2*l)^2
  let F₂ := 32*C/(2*l)^3
  let FΔ := 4*(2/(2*l)^2+2*C^2/(2*l)^4)
  let L₁ := 1+|floor|+F₁+FΔ
  let L₂ := 1+|floor|+F₂
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hF₁ : 0 ≤ F₁ := by dsimp only [F₁];positivity
  have hF₂ : 0 ≤ F₂ := by dsimp only [F₂];positivity
  have hFΔ : 0 ≤ FΔ := by dsimp only [FΔ];positivity
  have hL₁ : 0 < L₁ := by dsimp only [L₁];positivity
  have hL₂ : 0 < L₂ := by dsimp only [L₂];positivity
  have hFirstLe : F₁ ≤ L₁ := by dsimp only [L₁];linarith [abs_nonneg floor]
  have hSecondLe : F₂ ≤ L₂ := by dsimp only [L₂];linarith [abs_nonneg floor]
  have hChangeLe : FΔ ≤ L₁ := by dsimp only [L₁];linarith [abs_nonneg floor]
  have hFloor : floor ≤ min L₁ L₂ := by
    apply le_min
    · dsimp only [L₁]
      linarith [le_abs_self floor]
    · dsimp only [L₂]
      linarith [le_abs_self floor]
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure PUnit))
    (Measure.count : Measure Bool) Phat phatRaw hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨L₁,L₂,hL₁,hL₂,hFloor,?_⟩
  intro r ct
  refine ⟨DsNuisanceRegularityComponents.nuisance_twice_differentiable μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown
    model phatRaw qhatRaw normG normK hG r,?_,?_,?_⟩
  · intro P Q p q hBase
    constructor
    · intro d hd
      have h := first_derivative_bounds μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1
        normG normK hG hK d hd.1 _ hAC
      exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hFirstLe ENNReal.toReal_nonneg))
    · intro d e hd he _hRect
      have h := second_derivative_bounds μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1
        normG normK hG hK d e hd.1 he.1 _ hAC
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecondLe ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
  · intro P Q p q hBase d a t hDomain
    obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
    have h := taylor_remainder_bounds μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1
      normG normK hG hK d hDomain.1.1 Pt Qt t hAt.1 (trainingMarginal Phat) hAC
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecondLe (sq_nonneg t)) (sq_nonneg _)))
  · intro P Q p q hBase d e a t hDomain he _heAt
    obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
    have h := first_derivative_change_bounds μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1
      normG normK hG hK d e hDomain.1.1 he.1 Pt Qt t hAt.1 _ hAC
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChangeLe
        (abs_nonneg t)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))


/-- Assume [`phat` represents the density of `Phat` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hAnchor); [`l` is positive](hyp:hl); [`f₁` is measurable](hyp:hf₁); [`f₂` is measurable](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit))`](hyp:hK). Then [The full original lifted DS noShift model satisfies all four original nuisance predicates with shared constants and its actual fixed anchor marginal](goal). -/
lemma concrete_ds_uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (rModel l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (normG : SignedMeasure ((X × PUnit) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK) (floor : ℝ) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat rModel l u) trainingMarginal
    let p := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit)) (fun _ => True)
    ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧ floor ≤ min L₁ L₂ ∧ ∀ r ct : ℝ,
      Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK r dsGammaSlice (dsAlphaSlice f₁ f₂) ∧
      Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (liftAbsentLaw Phat) (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK r dsGammaSlice (dsAlphaSlice f₁ f₂) L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (liftAbsentLaw Phat) (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK r ct dsGammaSlice (dsAlphaSlice f₁ f₂) L₂ ∧
      Assumptions.FirstDerivativeChanges μX (Measure.count : Measure PUnit) (Measure.count : Measure Bool)
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (liftAbsentLaw Phat) (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK r ct dsGammaSlice (dsAlphaSlice f₁ f₂) L₁ := by
  dsimp only
  have hRep := AttPresentationComponents.absent_presentation_represents μX (Measure.count : Measure Bool)
    (fun _ => True) Phat phat hAnchor Phat phat hAnchor
  exact uniform_nuisance_regularity μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown _ (liftAbsentLaw Phat) _ _ hRep normG normK hG hK floor

end Papers.GeneralFunctional.DsUniformNuisanceComponents
