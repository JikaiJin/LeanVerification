module
public import Papers.GeneralFunctional.WadHessianIntegralComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadTargetHessianComponents
open WadCoefficientComponents WadTargetCoefficientComponents WadHessianIntegralComponents

/-- With [strict positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [for every `(v : ℝ)`, the bound `|derivWithin ω (Icc 0 1) v| ≤ B`](hyp:hWeight); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hQ); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK e`](hyp:he), [Physical weighted target coefficients have base-only caps and separate homogeneous caps for each original direction norm](goal). -/
lemma separate_weighted_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    let C := 1+4*|u| * (1+B)
    let K := 2*(1+B)
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
      |gammaNumerator (p,q) z| ≤ C ∧ |denominatorMap (p,q) z| ≤ C ∧
      |-derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1| ≤ C ∧
      |gammaNumerator d z| ≤ K*Nd ∧ |denominatorMap d z| ≤ K*Nd ∧
      |gammaNumerator e z| ≤ K*Ne ∧ |denominatorMap e z| ≤ K*Ne ∧
      |-derivWithin ω (Set.Icc 0 1) z.2*targetMass d.2 z.1| ≤ K*Nd ∧
      |-derivWithin ω (Set.Icc 0 1) z.2*targetMass e.2 z.1| ≤ K*Ne := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  dsimp only
  let C := 1+4*|u| * (1+B)
  let K := 2*(1+B)
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hcd := WadUniformDerivativeComponents.separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK d hd
  have hce := WadUniformDerivativeComponents.separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK e he
  have hmq := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (target_mass_bounds μX l u Cd model P Q p q hAd hQ)
  have hmd := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (direction_target_mass_bound μX normG normK hG hK d hd)
  have hme := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (direction_target_mass_bound μX normG normK hG hK e he)
  filter_upwards [hcd,hce,hmq,hmd,hme] with z hz hez hqz hdz hezMass
  refine ⟨hz.1,hz.2.1,hz.2.2.2.1,?_,hz.2.2.2.2.1,hz.2.2.2.2.2.2,hez.2.2.2.2.1,hez.2.2.2.2.2.2,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_nonneg (hl.le.trans hqz.1)]
    calc
      _ ≤ B*(4*|u|) := mul_le_mul (hWeight z.2) (hqz.2.trans (by linarith [le_abs_self u])) (hl.le.trans hqz.1) hB
      _ ≤ C := by dsimp only [C];nlinarith only [abs_nonneg u]
  · rw [abs_mul,abs_neg]
    exact (mul_le_mul (hWeight z.2) hdz (abs_nonneg _) hB).trans (by change B*Nd ≤ K*Nd; dsimp only [K]; nlinarith only [hNd,mul_nonneg hB hNd])
  · rw [abs_mul,abs_neg]
    exact (mul_le_mul (hWeight z.2) hezMass (abs_nonneg _) hB).trans (by change B*Ne ≤ K*Ne; dsimp only [K]; nlinarith only [hNe,mul_nonneg hB hNe])

/-- Assume [positivity of `l`](hyp:hl); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (v : ℝ), |derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hQ); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he). Then [The full physical mixed integrand is bounded by a base-only constant times both independent original direction norms](goal).

In notation: `have C := 1 + 4 * |u| * (1 + B); have K := 2 * (1 + B); have Nd := rawDirectionNorm μX intervalReference Measure.count normG normK d; have Ne := rawDirectionNorm μX intervalReference Measure.count normG normK e; ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e z| ≤ (4 * C / l ^ 2 + 4 * C ^ 2 / l ^ 3) * K ^ 2 * Nd * Ne`. -/
lemma mixed_integrand_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    let C := 1+4*|u| * (1+B)
    let K := 2*(1+B)
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    ∀ᵐ z ∂μX.prod intervalReference,|wadTargetMixedIntegrand ω p q d e z| ≤
      ((4*C/l^2+4*C^2/l^3)*K^2)*Nd*Ne := by
  dsimp only
  let C := 1+4*|u| * (1+B)
  let K := 2*(1+B)
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  filter_upwards [separate_weighted_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd hQ normG normK hG hK d e hd he] with z hz
  obtain ⟨hm,hn,hmB,hw,had,hbd,hae,hbe,hkd,hke⟩ := hz
  have h := AteTargetHessianComponents.weighted_mixed_homogeneous_bound _ _ _ _ _ _ _ _ _ C (K*Nd) (K*Ne) l
    hl hm hn hmB hw had hbd hae hbe hkd hke
  exact h.trans_eq (by ring)

/-- Assume [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the identity `Q=trainingMarginal P`](hyp:hQ), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK a`)](hyp:ha), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t)`)](hyp:hAt), and [the identity `Qt=trainingMarginal Pt`](hyp:hQt). Then [Changes of the full physical mixed integrand retain the path norm and both independent comparison-direction norms](goal).

The conclusion in notation is `have C := 1 + 4 * |u| * (1 + B); have K := 2 * (1 + B); have H := 2 * (2 / l ^ 2 + 2 * C ^ 2 / l ^ 4) + 4 * C / l ^ 3 + C * (2 / l ^ 3 + 6 * C ^ 3 / l ^ 6 + 4 * C / l ^ 4); have Na := rawDirectionNorm μX intervalReference Measure.count normG normK a; have Nd := rawDirectionNorm μX intervalReference Measure.count normG normK d; have Ne := rawDirectionNorm μX intervalReference Measure.count normG normK e; ∀ᵐ (z : X × ℝ) ∂μX.prod intervalReference, |WadHessianIntegralComponents.wadTargetMixedIntegrand ω (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e z - WadHessianIntegralComponents.wadTargetMixedIntegrand ω p q d e z| ≤ H * K ^ 3 * |t| * Na * Nd * Ne`. -/
lemma mixed_integrand_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (a d e : RawDirection (X × ℝ) Bool)
    (ha : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK a)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e)
    (Pt : ProbabilityMeasure ((X × ℝ) × Bool)) (Qt : ProbabilityMeasure (X × ℝ)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Pt Qt
      (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t)) (hQt : Qt=trainingMarginal Pt) :
    let C := 1+4*|u| * (1+B)
    let K := 2*(1+B)
    let H := 2*(2/l^2+2*C^2/l^4)+4*C/l^3+C*(2/l^3+6*C^3/l^6+4*C/l^4)
    let Na := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    ∀ᵐ z ∂μX.prod intervalReference,
      |wadTargetMixedIntegrand ω (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e z-
        wadTargetMixedIntegrand ω p q d e z| ≤ (H*K^3)*|t| *Na*Nd*Ne := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  dsimp only
  let C := 1+4*|u| * (1+B)
  let K := 2*(1+B)
  let Na := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK a
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  have hde := separate_weighted_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd hQ normG normK hG hK d e hd he
  have hdet := separate_weighted_coefficients μX l u Cd hl ω B hB hWeight model Pt Qt _ _ hAt hQt normG normK hG hK d e hd he
  have haa := separate_weighted_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd hQ normG normK hG hK a a ha ha
  have hMass := target_mass_affine_ae μX q a.2
    (DensityPresentationComponents.represented_density_integrable (μX.prod intervalReference) Q q hAd.2.2.1) ha.2.2.2.1
  have hMassZ := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hMass
  filter_upwards [hde,hdet,haa,hMassZ] with z hz htz haz hmass
  obtain ⟨hm,hn,hmB,hw,had,hbd,hae,hbe,hkd,hke⟩ := hz
  obtain ⟨hmt,hnt,hmtB,_hwt,_hadt,_hbdt,_haet,_hbet,_hkdt,_hket⟩ := htz
  obtain ⟨_hma,_hna,_hmBa,_hwa,hna,hma,_hna2,_hma2,hka,_hka2⟩ := haz
  have hnDiff : |gammaNumerator (Definitions.affineDensity p a.1 t,Definitions.affineDensity q a.2 t) z-gammaNumerator (p,q) z| ≤ |t| *(K*Na) := by
    rw [LinearRatioUniformComponents.map_affine,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left hna (abs_nonneg t)
  have hmDiff : |denominatorMap (Definitions.affineDensity p a.1 t,Definitions.affineDensity q a.2 t) z-denominatorMap (p,q) z| ≤ |t| *(K*Na) := by
    rw [LinearRatioUniformComponents.map_affine,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left hma (abs_nonneg t)
  have hwDiff : |-derivWithin ω (Set.Icc 0 1) z.2*targetMass (Definitions.affineDensity q a.2 t) z.1-
      (-derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1)| ≤ |t| *(K*Na) := by
    rw [hmass t]
    have heq : -derivWithin ω (Set.Icc 0 1) z.2*(targetMass q z.1+t*targetMass a.2 z.1)-
        (-derivWithin ω (Set.Icc 0 1) z.2*targetMass q z.1)=t*(-derivWithin ω (Set.Icc 0 1) z.2*targetMass a.2 z.1) := by ring
    rw [heq,abs_mul]
    exact mul_le_mul_of_nonneg_left hka (abs_nonneg t)
  have h := AteTargetHessianComponents.weighted_mixed_change_bound _ _ _ _ _ _ _ _ _ _ _ _ l C (K*Nd) (K*Ne) (|t| *(K*Na))
    hl hm hmt hn hnt hmB hmtB hw had hbd hae hbe hkd hke hnDiff hmDiff hwDiff
  exact h.trans_eq (by ring)

/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`B` is nonnegative](hyp:hB); [for every `v`, `|derivWithin ω (Set.Icc 0 1) v|` is at most `B`](hyp:hWeight); [for every `PQ ∈ model`, `PQ.2` equals `trainingMarginal PQ.1`](hyp:hNoShift); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω)`)](hyp:hRep); [for every `PQ ∈ model`, `χ PQ.1 PQ.2` equals `Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2`](hyp:hEq); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [Both complete original target Hessian clauses hold for the actual model-restricted target with positive constants fixed before all radii and windows](goal). -/
lemma target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1)
    (γ : ProbabilityMeasure ((X × ℝ) × Bool) → X × ℝ → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω))
    (χ : ProbabilityMeasure ((X × ℝ) × Bool) → ProbabilityMeasure (X × ℝ) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2)
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let C := 1+4*|u| * (1+B)
    let K := 2*(1+B)
    let H2 := (4*C/l^2+4*C^2/l^3)*K^2
    let H3 := (2*(2/l^2+2*C^2/l^4)+4*C/l^3+C*(2/l^3+6*C^3/l^6+4*C/l^4))*K^3
    ∀ r ct : ℝ,Assumptions.TargetHessianBounds μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model phat qhat normG normK χ r ct (1+H2) (1+H3) := by
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  dsimp only
  let C := 1+4*|u| * (1+B)
  let K := 2*(1+B)
  let H2 := (4*C/l^2+4*C^2/l^3)*K^2
  let H3 := (2*(2/l^2+2*C^2/l^4)+4*C/l^3+C*(2/l^3+6*C^3/l^6+4*C/l^4))*K^3
  intro r ct P Q p q hBase
  constructor
  · intro d e hd he hRect
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
    have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
    have hI := target_second_integral μX l u Cd hl ω hω model hNoShift phat qhat normG normK hG hK r γ hRep P Q p q hBase d e hd he hRect
    have hActual := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model phat qhat r χ (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq P Q p q d e hRect
    rw [hActual,hI.2]
    have hBound := mixed_integrand_bound μX l u Cd hl ω B hB hWeight model P Q p q hBase.1
      (hNoShift (P,Q) hBase.1.1) normG normK hG hK d e hd.1 he.1
    have hAbs : |∫ z,wadTargetMixedIntegrand ω p q d e z ∂μX.prod intervalReference| ≤ H2*Nd*Ne := by
      have hn := norm_integral_le_of_norm_le_const (μ := μX.prod intervalReference)
        (f := wadTargetMixedIntegrand ω p q d e) (C := H2*Nd*Ne)
        (hBound.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
      simpa [Real.norm_eq_abs] using hn
    exact hAbs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show H2 ≤ 1+H2 by linarith) hNd) hNe)
  · intro a d e b t hPath hd he hRect
    dsimp only
    intro hRectT
    let Pt := signedPathLaw P ((continuousReference μX).withDensityᵥ a.1) t
    let Qt := signedPathLaw Q ((μX.prod intervalReference).withDensityᵥ a.2) t
    let pt := Definitions.affineDensity p a.1 t
    let qt := Definitions.affineDensity q a.2 t
    let Na := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    have hNa : 0 ≤ Na := ENNReal.toReal_nonneg
    have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
    have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
    have hDirsT := Case1GapComponents.regular_rectangle_local_directions μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Pt Qt phat pt qhat qt normG normK d e r hd.1 he.1 hRectT
    obtain ⟨ρ,hρ,hSeg⟩ := hDirsT.1.2
    have hBaseT := Case1FeasibilityComponents.regular_base_of_segment μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Pt Qt phat pt qhat qt d r ρ hρ.le hSeg
    have hI0 := target_second_integral μX l u Cd hl ω hω model hNoShift phat qhat normG normK hG hK r γ hRep P Q p q hBase d e hd he hRect
    have hIt := target_second_integral μX l u Cd hl ω hω model hNoShift phat qhat normG normK hG hK r γ hRep Pt Qt pt qt hBaseT d e hDirsT.1 hDirsT.2 hRectT
    have hActual0 := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model phat qhat r χ (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq P Q p q d e hRect
    have hActualT := DsTargetHessianComponents.target_second_congr_on_rectangle μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model phat qhat r χ (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq Pt Qt pt qt d e hRectT
    change |targetSecondRaw μX intervalReference (Measure.count : Measure Bool) Pt Qt χ d e-
      targetSecondRaw μX intervalReference (Measure.count : Measure Bool) P Q χ d e| ≤ (1+H3)*|t| *Na*Nd*Ne
    rw [hActualT,hActual0,hIt.2,hI0.2,← integral_sub hIt.1 hI0.1]
    have hBound := mixed_integrand_change_bound μX l u Cd hl ω B hB hWeight model P Q p q hBase.1
      (hNoShift (P,Q) hBase.1.1) normG normK hG hK a d e hPath.1.1 hd.1 he.1 Pt Qt t hBaseT.1
      (hNoShift (Pt,Qt) hBaseT.1.1)
    have hAbs : |∫ z,wadTargetMixedIntegrand ω pt qt d e z-wadTargetMixedIntegrand ω p q d e z ∂μX.prod intervalReference| ≤
        H3*|t| *Na*Nd*Ne := by
      have hn := norm_integral_le_of_norm_le_const (μ := μX.prod intervalReference)
        (f := fun z => wadTargetMixedIntegrand ω pt qt d e z-wadTargetMixedIntegrand ω p q d e z)
        (C := H3*|t| *Na*Nd*Ne)
        (hBound.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
      simpa [Real.norm_eq_abs] using hn
    exact hAbs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show H3 ≤ 1+H3 by linarith) (abs_nonneg t)) hNa) hNd) hNe)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_actual_target_hessian_bounds in WadTargetHessianComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hdAnchor); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [One positive constant pair proves both original actual fixed weak WAD target Hessian bounds before every model radius, regularity radius, and path window](goal). -/
lemma concrete_actual_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hdAnchor : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    ∃ Lchi2 Lchi3 : ℝ,0 < Lchi2 ∧ 0 < Lchi3 ∧ ∀ rModel rReg ct : ℝ,
      let pSelected := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
      let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
      let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l/2) (2*u)
      let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => pSelected P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
      let model := noShiftLocalModel smooth
      let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
      Assumptions.TargetHessianBounds μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK χActual rReg ct Lchi2 Lchi3 := by
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  let C := 1+4*|u| * (1+B)
  let K := 2*(1+B)
  let H2 := (4*C/l^2+4*C^2/l^3)*K^2
  let H3 := (2*(2/l^2+2*C^2/l^4)+4*C/l^3+C*(2/l^3+6*C^3/l^6+4*C/l^4))*K^3
  have hl : 0 < l := hb.1
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hKnonneg : 0 ≤ K := by dsimp only [K];positivity
  have hH2 : 0 ≤ H2 := by dsimp only [H2];positivity
  have hH3 : 0 ≤ H3 := by dsimp only [H3];positivity
  refine ⟨1+H2,1+H3,by positivity,by positivity,?_⟩
  intro rModel rReg ct
  dsimp only
  let pSelected := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let qSelected := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l/2) (2*u)
  let model := noShiftLocalModel {P ∈ laws | ∀ᵐ x ∂μX,
    (fun dy : ℝ × Bool => pSelected P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (pSelected P)
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hRep := WadPhysicalSliceComponents.concrete_target_slice_representation μX Phat phat hp l u Cd rModel hb hdAnchor ω hω
  have hEq : ∀ PQ ∈ model,χActual PQ.1 PQ.2=Definitions.CsTargetFunctional (wadLinearMap ω) γ PQ.1 PQ.2 :=
    WadTargetComponents.concrete_actual_target_agreement μX Phat phat hp l u Cd rModel hb hdAnchor ω hω
  exact target_hessian_bounds μX l u Cd hl ω hω B hB.le hWeight model hNoShift γ hRep χActual hEq
    (pSelected Phat) (qSelected (trainingMarginal Phat)) normG normK hG hK rReg ct
end Papers.GeneralFunctional.WadTargetHessianComponents
