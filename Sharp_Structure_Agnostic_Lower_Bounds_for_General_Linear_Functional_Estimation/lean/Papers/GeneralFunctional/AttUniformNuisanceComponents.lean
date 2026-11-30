module

public import Papers.GeneralFunctional.LinearRatioUniformComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
open Papers.GeneralFunctional.AttNuisanceRegularityComponents
namespace Papers.GeneralFunctional.AttUniformNuisanceComponents

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [for almost every `z ∂μX.prod (Measure.count : Measure PUnit)`, `|q z|` is at most `Bq`](hyp:hqB); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit)) normG normK`](hyp:hd). Then [Original candidate data give base-only coefficient caps and homogeneous joint plus target direction caps with no unit-norm restriction](goal). -/
lemma separate_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (target : Bool) (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d : RawDirection (X × PUnit) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d) :
    let C := 1+4*|u|+|Bq|
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
    Measurable (numeratorMap target (p,q)) ∧ Measurable (controlMap (p,q)) ∧
    Measurable (numeratorMap target d) ∧ Measurable (controlMap d) ∧
    ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), 2*l ≤ controlMap (p,q) z ∧
      |numeratorMap target (p,q) z| ≤ C ∧ |controlMap (p,q) z| ≤ C ∧
      |numeratorMap target d z| ≤ 2*N ∧ |controlMap d z| ≤ 2*N := by
  dsimp only
  let C := 1+4*|u|+|Bq|
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  obtain ⟨_Rb,_hRb,hn,hm,_hBase⟩ := AttNuisanceRegularityComponents.base_coefficients μX target l u Bq hl model P Q p q hAd hqB
  obtain ⟨_Rd,_hRd,ha,hb,_hDir⟩ := AttNuisanceRegularityComponents.direction_coefficients μX target normG normK hG hK d hd
  have hBounds := AttScoreComponents.candidate_control_marginal_bounds μX l u model P Q p q hAd
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure PUnit))).ae hAd.2.2.2
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure PUnit)
    (Measure.count : Measure (Bool × Bool)) normG normK hG hK d hd
  have hg := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) d.1 N hN hNorm.1
  have hk := Case1FeasibilityComponents.ae_abs_of_top_bound (μX.prod (Measure.count : Measure PUnit)) d.2 N hN hNorm.2
  have hgz := (Measure.ae_ae_of_ae_prod hg).mono fun _ h => Measure.ae_count_iff.mp h
  refine ⟨hn,hm,ha,hb,?_⟩
  filter_upwards [hBounds,hSlices,hqB,hgz,hk] with z hz hs hqz hdz hkz
  have h01 := hs.1 (z.2,(false,true))
  change l ≤ p (z,(false,true)) ∧ p (z,(false,true)) ≤ u at h01
  have hM : 0 ≤ p (z,(false,false))+p (z,(false,true)) := by linarith [hz.1.1]
  refine ⟨hz.1.1,?_,?_,?_,?_⟩
  · cases target
    · change |p (z,(false,true))| ≤ C
      rw [abs_of_nonneg (hl.le.trans h01.1)]
      dsimp only [C]
      linarith [h01.2,le_abs_self u,abs_nonneg u,abs_nonneg Bq]
    · change |q z| ≤ C
      exact hqz.trans (by dsimp only [C];linarith [le_abs_self Bq,abs_nonneg u])
  · change |p (z,(false,false))+p (z,(false,true))| ≤ C
    rw [abs_of_nonneg hM]
    dsimp only [C]
    linarith [hz.1.2,le_abs_self u,abs_nonneg u,abs_nonneg Bq]
  · cases target
    · exact (hdz (false,true)).trans (by linarith)
    · exact hkz.trans (by linarith)
  · change |d.1 (z,(false,false))+d.1 (z,(false,true))| ≤ 2*N
    exact (abs_add_le _ _).trans (by linarith [hdz (false,false),hdz (false,true)])

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the almost-everywhere bounds `∀ᵐ (z : X × PUnit.{u_2 + 1}) ∂μX.prod Measure.count, |q z| ≤ Bq`](hyp:hqB); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{u_2 + 1}) × Bool × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{u_2 + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [absolute continuity of the indicated measures (`ν.AbsolutelyContinuous (μX.prod Measure.count)`)](hyp:hAC). Then [Bounds the sum of both original first derivatives under the prescribed dominated measure with one original raw-direction norm factor](goal).

In notation: `have C := 1 + 4 * |u| + |Bq|; have N := rawDirectionNorm μX Measure.count Measure.count normG normK d; eLpNorm (l2First (μX.prod Measure.count) (rawGamma attGammaSlice) p q d) ⊤ ν + eLpNorm (l2First (μX.prod Measure.count) (rawAlpha attAlphaSlice) p q d) ⊤ ν ≤ ENNReal.ofReal (8 * C / (2 * l) ^ 2 * N)`. -/
lemma first_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d : RawDirection (X × PUnit) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (ν : Measure (X × PUnit)) (hAC : ν ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+4*|u|+|Bq|
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
    eLpNorm (l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma attGammaSlice) p q d) ⊤ ν+
      eLpNorm (l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha attAlphaSlice) p q d) ⊤ ν ≤
        ENNReal.ofReal ((8*C/(2*l)^2)*N) := by
  dsimp only
  let C := 1+4*|u|+|Bq|
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
  have hC : 0 < C := by dsimp only [C];positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hOne (target : Bool) : eLpNorm (l2First (μX.prod (Measure.count : Measure PUnit))
      (LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap) p q d) ⊤ ν ≤
        ENNReal.ofReal ((4*C/(2*l)^2)*N) := by
    obtain ⟨hn,hm,ha,hb,hc⟩ := separate_coefficients μX target l u Bq hl model P Q p q hAd hqB normG normK hG hK d hd
    have h := LinearRatioUniformComponents.first_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC
      (numeratorMap target) controlMap p q d hn hm ha hb (2*l) C (2*N) (by positivity) hC.le (by positivity)
      (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hc.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩)
    exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hγ := hOne false
  have hα := hOne true
  rw [ratio_false_eq_gamma] at hγ
  rw [ratio_true_eq_alpha] at hα
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd); [for almost every `z` under `μX.prod Measure.count`, the bound `|q z| ≤ Bq`](hyp:hqB); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`](hyp:he); [absolute continuity of `ν` with respect to `(μX.prod Measure.count)`](hyp:hAC), [Bounds the sum of both original mixed derivatives with both original raw-direction norm factors](goal). -/
lemma second_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d e : RawDirection (X × PUnit) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK e)
    (ν : Measure (X × PUnit)) (hAC : ν ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+4*|u|+|Bq|
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK e
    eLpNorm (l2Second (μX.prod (Measure.count : Measure PUnit)) (rawGamma attGammaSlice) p q d e) ⊤ ν+
      eLpNorm (l2Second (μX.prod (Measure.count : Measure PUnit)) (rawAlpha attAlphaSlice) p q d e) ⊤ ν ≤
        ENNReal.ofReal ((32*C/(2*l)^3)*Nd*Ne) := by
  dsimp only
  let C := 1+4*|u|+|Bq|
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK e
  have hC : 0 < C := by dsimp only [C];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hOne (target : Bool) : eLpNorm (l2Second (μX.prod (Measure.count : Measure PUnit))
      (LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap) p q d e) ⊤ ν ≤
        ENNReal.ofReal ((16*C/(2*l)^3)*Nd*Ne) := by
    obtain ⟨hn,hm,had,hbd,hcd⟩ := separate_coefficients μX target l u Bq hl model P Q p q hAd hqB normG normK hG hK d hd
    obtain ⟨_hn,_hm,hae,hbe,hce⟩ := separate_coefficients μX target l u Bq hl model P Q p q hAd hqB normG normK hG hK e he
    have h := LinearRatioUniformComponents.second_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC
      (numeratorMap target) controlMap p q d e hn hm had hbd hae hbe (2*l) C (2*Nd) (2*Ne)
        (by positivity) hC.le (by positivity) (by positivity)
      (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
      (hcd.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (hce.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩)
    exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hγ := hOne false
  have hα := hOne true
  rw [ratio_false_eq_gamma] at hγ
  rw [ratio_true_eq_alpha] at hα
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the almost-everywhere bounds `∀ᵐ (z : X × PUnit.{u_2 + 1}) ∂μX.prod Measure.count, |q z| ≤ Bq`](hyp:hqB); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{u_2 + 1}) × Bool × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{u_2 + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt); [absolute continuity of the indicated measures (`(↑ν).AbsolutelyContinuous (μX.prod Measure.count)`)](hyp:hAC). Then [Bounds both summed L2 Taylor remainders under the actual dominated probability law using the original endpoint presentation for denominator positivity](goal).

In notation: `have C := 1 + 4 * |u| + |Bq|; have N := rawDirectionNorm μX Measure.count Measure.count normG normK d; eLpNorm (fun z => rawGamma attGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawGamma attGammaSlice p q z - t * l2First (μX.prod Measure.count) (rawGamma attGammaSlice) p q d z) 2 ↑ν + eLpNorm (fun z => rawAlpha attAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawAlpha attAlphaSlice p q z - t * l2First (μX.prod Measure.count) (rawAlpha attAlphaSlice) p q d z) 2 ↑ν ≤ ENNReal.ofReal (32 * C / (2 * l) ^ 3 * t ^ 2 * N ^ 2)`. -/
lemma taylor_remainder_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d : RawDirection (X × PUnit) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (Pt : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Qt : ProbabilityMeasure (X × PUnit)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (ν : ProbabilityMeasure (X × PUnit)) (hAC : (ν : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+4*|u|+|Bq|
    let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
    eLpNorm (fun z => rawGamma attGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma attGammaSlice p q z-t*l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma attGammaSlice) p q d z)
      2 (ν : Measure (X × PUnit))+
    eLpNorm (fun z => rawAlpha attAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawAlpha attAlphaSlice p q z-t*l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha attAlphaSlice) p q d z)
      2 (ν : Measure (X × PUnit)) ≤ ENNReal.ofReal ((32*C/(2*l)^3)*t^2*N^2) := by
  dsimp only
  let C := 1+4*|u|+|Bq|
  let N := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
  have hC : 0 < C := by dsimp only [C];positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hEndpoint := AttScoreComponents.candidate_control_marginal_bounds μX l u model Pt Qt
    (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hAt
  have hDen : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit),2*l ≤ controlMap (p,q) z+t*controlMap d z := by
    filter_upwards [hEndpoint] with z hz
    have hh : 2*l ≤ controlMap (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z := hz.1.1
    rw [LinearRatioUniformComponents.map_affine] at hh
    exact hh
  have hOne (target : Bool) :
      eLpNorm (fun z => LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap
        (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
        LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap p q z-
        t*l2First (μX.prod (Measure.count : Measure PUnit))
          (LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap) p q d z)
        2 (ν : Measure (X × PUnit)) ≤ ENNReal.ofReal ((16*C/(2*l)^3)*t^2*N^2) := by
    obtain ⟨hn,hm,ha,hb,hc⟩ := separate_coefficients μX target l u Bq hl model P Q p q hAd hqB normG normK hG hK d hd
    have h := LinearRatioUniformComponents.taylor_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC
      (numeratorMap target) controlMap p q d hn hm ha hb (2*l) C (2*N) t (by positivity) hC.le (by positivity)
        (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hc.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) hDen
    exact h.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hγ := hOne false
  have hα := hOne true
  rw [ratio_false_eq_gamma] at hγ
  rw [ratio_true_eq_alpha] at hα
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ Bq`](hyp:hqB), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit)) normG normK e`)](hyp:he), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |Definitions.affineDensity q d.2 t z| ≤ Bq`](hyp:hqAt), and [absolute continuity `ν ≪ μX.prod (Measure.count : Measure PUnit)`](hyp:hAC). Then [Bounds the original maximum of both first-derivative changes with the time factor and both direction norm factors](goal).

The conclusion in notation is `have C := 1 + 4 * |u| + |Bq|; have K := 2 / (2 * l) ^ 2 + 2 * C ^ 2 / (2 * l) ^ 4; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; max (eLpNorm (fun z => l2First (μX.prod Measure.count) (rawGamma attGammaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod Measure.count) (rawGamma attGammaSlice) p q e z) ⊤ ν) (eLpNorm (fun z => l2First (μX.prod Measure.count) (rawAlpha attAlphaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod Measure.count) (rawAlpha attAlphaSlice) p q e z) ⊤ ν) ≤ ENNReal.ofReal (4 * K * |t| * Nd * Ne)`. -/
lemma first_derivative_change_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
    (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK)
    (d e : RawDirection (X × PUnit) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit)) normG normK e)
    (Pt : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Qt : ProbabilityMeasure (X × PUnit)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (hqAt : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |Definitions.affineDensity q d.2 t z| ≤ Bq)
    (ν : Measure (X × PUnit)) (hAC : ν ≪ μX.prod (Measure.count : Measure PUnit)) :
    let C := 1+4*|u|+|Bq|
    let K := 2/(2*l)^2+2*C^2/(2*l)^4
    let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK e
    max (eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma attGammaSlice)
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
      l2First (μX.prod (Measure.count : Measure PUnit)) (rawGamma attGammaSlice) p q e z) ⊤ ν)
      (eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha attAlphaSlice)
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
      l2First (μX.prod (Measure.count : Measure PUnit)) (rawAlpha attAlphaSlice) p q e z) ⊤ ν) ≤
        ENNReal.ofReal ((4*K)*|t| *Nd*Ne) := by
  dsimp only
  let C := 1+4*|u|+|Bq|
  let K := 2/(2*l)^2+2*C^2/(2*l)^4
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool)) normG normK e
  have hC : 0 < C := by dsimp only [C];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hOne (target : Bool) :
      eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure PUnit))
        (LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap)
        (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
        l2First (μX.prod (Measure.count : Measure PUnit))
          (LinearRatioRegularityComponents.ratioValue (numeratorMap target) controlMap) p q e z) ⊤ ν ≤
            ENNReal.ofReal ((4*K)*|t| *Nd*Ne) := by
    obtain ⟨hn,hm,had,hbd,hcd⟩ := separate_coefficients μX target l u Bq hl model P Q p q hAd hqB normG normK hG hK d hd
    obtain ⟨_hn,_hm,hae,hbe,hce⟩ := separate_coefficients μX target l u Bq hl model P Q p q hAd hqB normG normK hG hK e he
    obtain ⟨_hnt,_hmt,_haet,_hbet,hct⟩ := separate_coefficients μX target l u Bq hl model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hAt hqAt normG normK hG hK e he
    have h := LinearRatioUniformComponents.first_change_bound (μX.prod (Measure.count : Measure PUnit)) ν hAC
      (numeratorMap target) controlMap p q d e hn hm had hbd hae hbe (2*l) C (2*Nd) (2*Ne) t
        (by positivity) hC.le (by positivity) (by positivity)
        (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
        (hcd.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩) (hce.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2⟩)
        (hct.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
    exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [K];ring))
  have hγ := hOne false
  have hα := hOne true
  rw [ratio_false_eq_gamma] at hγ
  rw [ratio_true_eq_alpha] at hα
  exact max_le hγ hα

/-- Assume [positivity `0 < l`](hyp:hl), and [every pair in the model has an admissible selected training and target density presentation, including model membership, both density representations, and integrable admitted raw slices almost everywhere in the outer covariate](hyp:hAdAll), and [the quantified bounds and implications `∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |qSelected PQ.2 z| ≤ Bq`](hyp:hqB), and [the density representation `RepresentsDensity ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) Phat phatRaw`](hyp:hAnchor), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK`)](hyp:hK). Then [Chooses shared positive constants before all regularity radii and windows and proves all four original ATT nuisance predicates under the actual fixed anchor marginal](goal).

The conclusion in notation is `∃ L₁ L₂, 0 < L₁ ∧ 0 < L₂ ∧ floor ≤ min L₁ L₂ ∧ ∀ (r ct : ℝ), Assumptions.NuisanceTwiceDifferentiable μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r attGammaSlice attAlphaSlice ∧ Assumptions.NuisanceDerivativesBounded μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r attGammaSlice attAlphaSlice L₁ L₂ ∧ Assumptions.NuisanceTaylorRemainders μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r ct attGammaSlice attAlphaSlice L₂ ∧ Assumptions.FirstDerivativeChanges μX Measure.count Measure.count {h | ∀ (o : PUnit.{u_2 + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r ct attGammaSlice attAlphaSlice L₁`. -/
lemma uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit)))
    (pSelected : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)) → (X × PUnit) × (Bool × Bool) → ℝ)
    (qSelected : ProbabilityMeasure (X × PUnit) → X × PUnit → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2))
    (hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |qSelected PQ.2 z| ≤ Bq)
    (Phat : ProbabilityMeasure ((X × PUnit) × (Bool × Bool)))
    (phatRaw : (X × PUnit) × (Bool × Bool) → ℝ) (qhatRaw : X × PUnit → ℝ)
    (hAnchor : RepresentsDensity ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) Phat phatRaw)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit)).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit)) normK) (floor : ℝ) :
    ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧ floor ≤ min L₁ L₂ ∧ ∀ r ct : ℝ,
      Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r attGammaSlice attAlphaSlice ∧
      Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r attGammaSlice attAlphaSlice L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r ct attGammaSlice attAlphaSlice L₂ ∧
      Assumptions.FirstDerivativeChanges μX (Measure.count : Measure PUnit) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model Phat phatRaw qhatRaw normG normK r ct attGammaSlice attAlphaSlice L₁ := by
  let C := 1+4*|u|+|Bq|
  let F₁ := 8*C/(2*l)^2
  let F₂ := 32*C/(2*l)^3
  let FΔ := 4*(2/(2*l)^2+2*C^2/(2*l)^4)
  let L₁ := 1+|floor|+F₁+FΔ
  let L₂ := 1+|floor|+F₂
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
    (Measure.count : Measure (Bool × Bool)) Phat phatRaw hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × PUnit)) ≪ μX.prod (Measure.count : Measure PUnit) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hRawQ (P : ProbabilityMeasure ((X × PUnit) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit))
      (p : (X × PUnit) × (Bool × Bool) → ℝ) (q : X × PUnit → ℝ)
      (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
        (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q) :
      ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q z| ≤ Bq := by
    have hLaw := hAdAll (P,Q) hAd.1
    have heq : q =ᵐ[μX.prod (Measure.count : Measure PUnit)] qSelected Q :=
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hAd.2.2.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ Q (qSelected Q) hLaw.2.2.1)
    filter_upwards [heq,hqB (P,Q) hAd.1] with z hz hb
    rw [hz]
    exact hb
  refine ⟨L₁,L₂,hL₁,hL₂,hFloor,?_⟩
  intro r ct
  refine ⟨AttNuisanceRegularityComponents.nuisances_twice_differentiable μX l u Bq hl model pSelected qSelected
    hAdAll hqB phatRaw qhatRaw normG normK hG hK r,?_,?_,?_⟩
  · intro P Q p q hBase
    constructor
    · intro d hd
      have h := first_derivative_bounds μX l u Bq hl model P Q p q hBase.1 (hRawQ P Q p q hBase.1)
        normG normK hG hK d hd.1 _ hAC
      exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hFirstLe ENNReal.toReal_nonneg))
    · intro d e hd he _hRect
      have h := second_derivative_bounds μX l u Bq hl model P Q p q hBase.1 (hRawQ P Q p q hBase.1)
        normG normK hG hK d e hd.1 he.1 _ hAC
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecondLe ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
  · intro P Q p q hBase d a t hDomain
    obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
    have h := taylor_remainder_bounds μX l u Bq hl model P Q p q hBase.1 (hRawQ P Q p q hBase.1)
      normG normK hG hK d hDomain.1.1 Pt Qt t hAt.1 (trainingMarginal Phat) hAC
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecondLe (sq_nonneg t)) (sq_nonneg _)))
  · intro P Q p q hBase d e a t hDomain he _heAt
    obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
    have h := first_derivative_change_bounds μX l u Bq hl model P Q p q hBase.1 (hRawQ P Q p q hBase.1)
      normG normK hG hK d e hDomain.1.1 he.1 Pt Qt t hAt.1
        (hRawQ Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hAt.1) _ hAC
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChangeLe
        (abs_nonneg t)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))

/-- [The original anchored singleton presentation returns the literal original anchor density independently of its unused input singleton coordinate](goal). -/
lemma absent_anchor_value {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) (regular : (X × W → ℝ) → Prop)
    (Phat : ProbabilityMeasure (X × W)) (phat : X × W → ℝ) :
    absentPresentation μX μW regular Phat phat (liftAbsentLaw Phat) = (fun o => phat (o.1.1,o.2)) := by
  funext o
  change anchoredApplicationDensity (μX.prod μW) regular Phat phat (dropAbsentLaw (liftAbsentLaw Phat)) (o.1.1,o.2) = _
  rw [AttLawComponents.drop_lift]
  simp [anchoredApplicationDensity]

/-- Assume [`phat` represents the density of `Phat` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hAnchor); [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod absentReference).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod absentReference)`](hyp:hK). Then [Derives the complete original four-predicate nuisance regularity bundle for the full original ATT model,original selectors and fixed anchor with common positive constants exceeding any prescribed floor](goal). -/
lemma concrete_att_uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (rModel l u : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × PUnit) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod absentReference).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod absentReference) normK) (floor : ℝ) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat rModel l u) attTargetLaw
    let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod absentReference) (fun _ => True)
    ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧ floor ≤ min L₁ L₂ ∧ ∀ r ct : ℝ,
      Assumptions.NuisanceTwiceDifferentiable μX absentReference (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat))) normG normK r attGammaSlice attAlphaSlice ∧
      Assumptions.NuisanceDerivativesBounded μX absentReference (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (liftAbsentLaw Phat) (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
          normG normK r attGammaSlice attAlphaSlice L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX absentReference (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (liftAbsentLaw Phat) (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
          normG normK r ct attGammaSlice attAlphaSlice L₂ ∧
      Assumptions.FirstDerivativeChanges μX absentReference (Measure.count : Measure (Bool × Bool))
        {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (liftAbsentLaw Phat) (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
          normG normK r ct attGammaSlice attAlphaSlice L₁ := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat rModel l u) attTargetLaw
  let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod absentReference) (fun _ => True)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit)
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX Phat phat hAnchor rModel l u hl PQ.1 PQ.2 hPQ
  have hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit), |q PQ.2 z| ≤ u/l := by
    intro PQ hPQ
    filter_upwards [AttScoreComponents.full_model_target_bounds μX phat rModel l u hl PQ.1 PQ.2 hPQ] with z hz
    change |applicationDensity (μX.prod absentReference) (fun _ => True) PQ.2 z| ≤ u/l
    rw [abs_of_nonneg (by linarith [hz.1])]
    exact hz.2
  have hLift := AttPresentationComponents.absent_presentation_represents μX (Measure.count : Measure (Bool × Bool))
    (fun _ => True) Phat phat hAnchor Phat phat hAnchor
  simpa only [model,p,q,absentReference,absent_anchor_value] using
    (uniform_nuisance_regularity μX l u (u/l) hl model p q hAdAll hqB (liftAbsentLaw Phat)
      (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat))) hLift normG normK hG hK floor)

end Papers.GeneralFunctional.AttUniformNuisanceComponents
