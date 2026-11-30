module
public import Papers.GeneralFunctional.WadUniformDerivativeComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadUniformNuisanceComponents
open WadCoefficientComponents WadAlphaFirstComponents WadAlphaMixedComponents WadUniformDerivativeComponents

/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`B` is nonnegative](hyp:hB); [for every `v`, `|derivWithin ω (Set.Icc 0 1) v|` is at most `B`](hyp:hWeight); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt); [`(ν : Measure (X × ℝ))` is absolutely continuous with respect to `μX.prod intervalReference`](hyp:hAC). Then [Both actual nuisance Taylor remainders retain the original squared direction factor for both time signs under every dominated probability law](goal). -/
lemma taylor_remainder_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (Pt : ProbabilityMeasure ((X × ℝ) × Bool)) (Qt : ProbabilityMeasure (X × ℝ)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (ν : ProbabilityMeasure (X × ℝ)) (hAC : (ν : Measure (X × ℝ)) ≪ μX.prod intervalReference) :
    let C := 1+4*|u| * (1+B)
    let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    eLpNorm (fun z => rawGamma continuousGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma continuousGammaSlice p q z-t*l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d z) 2 (ν : Measure (X × ℝ))+
    eLpNorm (fun z => rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawAlpha (wadAlphaSlice ω) p q z-t*l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d z) 2 (ν : Measure (X × ℝ)) ≤
        ENNReal.ofReal ((32*C*(1+B)^2/l^3)*t^2*N^2) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  dsimp only
  let C := 1+4*|u| * (1+B)
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let D := 2*(1+B)*N
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D];positivity
  have hc := separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK d hd
  have hct := separate_coefficients μX l u Cd hl ω B hB hWeight model Pt Qt _ _ hAt normG normK hG hK d hd
  have hDen : ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z+t*denominatorMap d z := by
    filter_upwards [hct] with z hz
    have hh := hz.1
    rw [LinearRatioUniformComponents.map_affine] at hh
    exact hh
  obtain ⟨_Rb,_hRb,hn,hm,_hBase⟩ := gamma_base_coefficients μX p q hAd.2.1.1 l u Cd hl (hAd.2.2.2.mono fun _ hx => hx.1)
  obtain ⟨_Rd,_hRd,ha,hb,_hDir⟩ := gamma_direction_coefficients μX normG normK hG hK d hd
  have hγ := LinearRatioUniformComponents.taylor_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d hn hm ha hb l C D t hl hC hD
    (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1⟩) (hc.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩) hDen
  rw [gamma_ratio_formula] at hγ
  have hα : eLpNorm (fun z => rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawAlpha (wadAlphaSlice ω) p q z-t*l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d z) 2 (ν : Measure (X × ℝ)) ≤
        ENNReal.ofReal ((4*C/l^3)*t^2*D^2) := by
    have hRep := alpha_first_representation μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d hd
    have hRaw := alpha_affine_ratio_ae μX ω p q d
      (DensityPresentationComponents.represented_density_integrable (continuousReference μX) P p hAd.2.1) hd.2.1
    have hAbs : ∀ᵐ z ∂(ν : Measure (X × ℝ)),‖rawAlpha (wadAlphaSlice ω) (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) z-rawAlpha (wadAlphaSlice ω) p q z-
        t*l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d z‖ ≤ (4*C/l^3)*t^2*D^2 := by
      filter_upwards [hRep.filter_mono hAC.ae_le,hRaw.filter_mono hAC.ae_le,hc.filter_mono hAC.ae_le,hDen.filter_mono hAC.ae_le] with z hrep hraw hz ht
      rw [Real.norm_eq_abs,hrep,hraw t,alpha_ratio_formula]
      exact AteUniformBoundsComponents.ratio_taylor_homogeneous_bound _ _ _ _ C D t l hl
        hz.1 ht hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2
    simpa using (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAbs)
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [D]
  ring

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e`)](hyp:he), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt), and [absolute continuity `ν ≪ μX.prod intervalReference`](hyp:hAC). Then [The maximum of both actual first-derivative changes retains both independent direction factors along every original admitted endpoint](goal).

The conclusion in notation is `have C := 1 + 4 * |u| * (1 + B); have K := 2 / l ^ 2 + 2 * C ^ 2 / l ^ 4; have Nd := rawDirectionNorm μX intervalReference Measure.count normG normK d; have Ne := rawDirectionNorm μX intervalReference Measure.count normG normK e; max (eLpNorm (fun z => l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q e z) ⊤ ν) (eLpNorm (fun z => l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q e z) ⊤ ν) ≤ ENNReal.ofReal (4 * (1 + B) ^ 2 * K * |t| * Nd * Ne)`. -/
lemma first_derivative_change_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e)
    (Pt : ProbabilityMeasure ((X × ℝ) × Bool)) (Qt : ProbabilityMeasure (X × ℝ)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (ν : Measure (X × ℝ)) (hAC : ν ≪ μX.prod intervalReference) :
    let C := 1+4*|u| * (1+B)
    let K := 2/l^2+2*C^2/l^4
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    max (eLpNorm (fun z => l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice)
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q e z) ⊤ ν)
      (eLpNorm (fun z => l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω))
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q e z) ⊤ ν) ≤
        ENNReal.ofReal ((4*(1+B)^2*K)*|t| *Nd*Ne) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  dsimp only
  let C := 1+4*|u| * (1+B)
  let K := 2/l^2+2*C^2/l^4
  let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
  let D := 2*(1+B)*Nd
  let E := 2*(1+B)*Ne
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D];positivity
  have hE : 0 ≤ E := by dsimp only [E];positivity
  have hcd := separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK d hd
  have hce := separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK e he
  have hct := separate_coefficients μX l u Cd hl ω B hB hWeight model Pt Qt _ _ hAt normG normK hG hK e he
  obtain ⟨_Rb,_hRb,hn,hm,_hBase⟩ := gamma_base_coefficients μX p q hAd.2.1.1 l u Cd hl (hAd.2.2.2.mono fun _ hx => hx.1)
  obtain ⟨_Rd,_hRd,had,hbd,_hDir⟩ := gamma_direction_coefficients μX normG normK hG hK d hd
  obtain ⟨_Re,_hRe,hae,hbe,_hComp⟩ := gamma_direction_coefficients μX normG normK hG hK e he
  have hγ := LinearRatioUniformComponents.first_change_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d e hn hm had hbd hae hbe l C D E t hl hC hD hE
    (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1⟩) (hcd.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩)
    (hce.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩) (hct.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1⟩)
  rw [gamma_ratio_formula] at hγ
  have hα : eLpNorm (fun z => l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω))
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
      l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q e z) ⊤ ν ≤ ENNReal.ofReal (K*E*(|t| *D)) := by
    have hRep0 := alpha_first_representation μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK e he
    have hRept := alpha_first_representation μX l u Cd hl ω hω model Pt Qt _ _ hAt normG normK hG hK e he
    have hRaw := alpha_numerator_affine_ae μX ω p d.1
      (DensityPresentationComponents.represented_density_integrable (continuousReference μX) P p hAd.2.1) hd.2.1
    have hRawZ := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hRaw
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hRep0.filter_mono hAC.ae_le,hRept.filter_mono hAC.ae_le,hRawZ.filter_mono hAC.ae_le,
      hcd.filter_mono hAC.ae_le,hce.filter_mono hAC.ae_le,hct.filter_mono hAC.ae_le] with z hrep0 hrept hraw hz hez htz
    rw [Real.norm_eq_abs,hrep0,hrept]
    have hnDiff : |alphaNumerator ω (Definitions.affineDensity p d.1 t) z-alphaNumerator ω p z| ≤ |t| *D := by
      rw [hraw z.2 t,add_sub_cancel_left,abs_mul]
      exact mul_le_mul_of_nonneg_left hz.2.2.2.2.2.1 (abs_nonneg t)
    have hmDiff : |denominatorMap (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z-denominatorMap (p,q) z| ≤ |t| *D := by
      rw [LinearRatioUniformComponents.map_affine,add_sub_cancel_left,abs_mul]
      exact mul_le_mul_of_nonneg_left hz.2.2.2.2.2.2 (abs_nonneg t)
    exact AteFirstDerivativeChangeComponents.first_ratio_change_bound _ _ _ _ _ _ l C E (|t| *D) hl
      hz.1 htz.1 hz.2.2.1 hz.2.2.2.1 htz.2.2.2.1 hez.2.2.2.2.2.1 hez.2.2.2.2.2.2 hnDiff hmDiff
  apply max_le
  · exact hγ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [D,E,K];ring))
  · exact hα.trans_eq (congrArg ENNReal.ofReal (by dsimp only [D,E,K];ring))

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (v : ℝ), |derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hAnchor); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [The complete original Taylor remainder predicate holds under the fixed anchor marginal for all radii and path windows](goal).

In notation: `have C := 1 + 4 * |u| * (1 + B); ∀ (r ct : ℝ), Assumptions.NuisanceTaylorRemainders μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat phat qhat normG normK r ct continuousGammaSlice (wadAlphaSlice ω) (32 * C * (1 + B) ^ 2 / l ^ 3)`. -/
lemma taylor_remainders {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let C := 1+4*|u| * (1+B)
    ∀ r ct : ℝ,Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Phat phat qhat normG normK r ct continuousGammaSlice (wadAlphaSlice ω)
      (32*C*(1+B)^2/l^3) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference)
    (Measure.count : Measure Bool) Phat phat hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  dsimp only
  intro r ct P Q p q hBase d a t hPath
  obtain ⟨Pt,Qt,_hPt,_hQt,hAt⟩ := hPath.2.1 t hPath.2.2.1
  exact taylor_remainder_bounds μX l u Cd hl ω hω B hB hWeight model P Q p q hBase.1 normG normK hG hK d hPath.1.1
    Pt Qt t hAt.1 (trainingMarginal Phat) hAC

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [nonnegativity of `B`](hyp:hB); [for every `(v : ℝ)`, the bound `|derivWithin ω (Icc 0 1) v| ≤ B`](hyp:hWeight); [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hAnchor); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK), [The complete original first-derivative change predicate keeps the maximum and both endpoint feasibility conditions for all radii and path windows](goal). -/
lemma first_derivative_changes {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let C := 1+4*|u| * (1+B)
    ∀ r ct : ℝ,Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Phat phat qhat normG normK r ct continuousGammaSlice (wadAlphaSlice ω)
      (4*(1+B)^2*(2/l^2+2*C^2/l^4)) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference)
    (Measure.count : Measure Bool) Phat phat hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  dsimp only
  intro r ct P Q p q hBase d e a t hPath he _heEnd
  obtain ⟨Pt,Qt,_hPt,_hQt,hAt⟩ := hPath.2.1 t hPath.2.2.1
  exact first_derivative_change_bounds μX l u Cd hl ω hω B hB hWeight model P Q p q hBase.1 normG normK hG hK d e hPath.1.1 he.1
    Pt Qt t hAt.1 (trainingMarginal Phat : Measure (X × ℝ)) hAC

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight), and [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hAnchor), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [Shared positive constants above any floor prove all four original WAD nuisance regularity predicates before every radius and path window](goal).

The conclusion in notation is `have C := 1 + 4 * |u| * (1 + B); have F1 := 8 * C * (1 + B) / l ^ 2; have F2 := 32 * C * (1 + B) ^ 2 / l ^ 3; have Fdelta := 4 * (1 + B) ^ 2 * (2 / l ^ 2 + 2 * C ^ 2 / l ^ 4); have L1 := 1 + |floor| + F1 + Fdelta; have L2 := 1 + |floor| + F2; 0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ (r ct : ℝ), Assumptions.NuisanceTwiceDifferentiable μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω) ∧ Assumptions.NuisanceDerivativesBounded μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω) L1 L2 ∧ Assumptions.NuisanceTaylorRemainders μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat phat qhat normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L2 ∧ Assumptions.FirstDerivativeChanges μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat phat qhat normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L1`. -/
lemma uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) (floor : ℝ) :
    let C := 1+4*|u| * (1+B)
    let F1 := 8*C*(1+B)/l^2
    let F2 := 32*C*(1+B)^2/l^3
    let Fdelta := 4*(1+B)^2*(2/l^2+2*C^2/l^4)
    let L1 := 1+|floor|+F1+Fdelta
    let L2 := 1+|floor|+F2
    0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ r ct : ℝ,
      Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω) ∧
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω) L1 L2 ∧
      Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat phat qhat normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L2 ∧
      Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat phat qhat normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L1 := by
  dsimp only
  let C := 1+4*|u| * (1+B)
  let F1 := 8*C*(1+B)/l^2
  let F2 := 32*C*(1+B)^2/l^3
  let Fdelta := 4*(1+B)^2*(2/l^2+2*C^2/l^4)
  let L1 := 1+|floor|+F1+Fdelta
  let L2 := 1+|floor|+F2
  have hC : 0 < C := by dsimp only [C];positivity
  have hF1 : 0 ≤ F1 := by dsimp only [F1];positivity
  have hF2 : 0 ≤ F2 := by dsimp only [F2];positivity
  have hFd : 0 ≤ Fdelta := by dsimp only [Fdelta];positivity
  have hL1 : 0 < L1 := by dsimp only [L1];positivity
  have hL2 : 0 < L2 := by dsimp only [L2];positivity
  have hFloor : floor ≤ min L1 L2 := le_min
    (by dsimp only [L1];linarith [le_abs_self floor]) (by dsimp only [L2];linarith [le_abs_self floor])
  have h1 : F1 ≤ L1 := by dsimp only [L1];linarith [abs_nonneg floor]
  have h2 : F2 ≤ L2 := by dsimp only [L2];linarith [abs_nonneg floor]
  have hdelta : Fdelta ≤ L1 := by dsimp only [L1];linarith [abs_nonneg floor]
  refine ⟨hL1,hL2,hFloor,?_⟩
  intro r ct
  refine ⟨WadNuisanceC2Components.nuisances_twice_differentiable μX l u Cd r hl ω hω model phat qhat normG normK hG hK,?_,?_,?_⟩
  · intro P Q p q hBase
    obtain ⟨hFirst,hSecond⟩ := derivatives_bounded μX l u Cd hl ω hω B hB hWeight model Phat phat qhat hAnchor normG normK hG hK r P Q p q hBase
    constructor
    · intro d hd
      exact (hFirst d hd).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg))
    · intro d e hd he hRel
      exact (hSecond d e hd he hRel).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
  · intro P Q p q hBase d a t hPath
    have h := taylor_remainders μX l u Cd hl ω hω B hB hWeight model Phat phat qhat hAnchor normG normK hG hK r ct P Q p q hBase d a t hPath
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg t)) (sq_nonneg _)))
  · intro P Q p q hBase d e a t hPath he heEnd
    have h := first_derivative_changes μX l u Cd hl ω hω B hB hWeight model Phat phat qhat hAnchor normG normK hG hK r ct P Q p q hBase d e a t hPath he heEnd
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdelta (abs_nonneg t)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_uniform_nuisance_regularity in WadUniformNuisanceComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [One shared positive constant pair above any floor proves all four original nuisance regularity predicates on every original WAD radius and path window](goal). -/
lemma concrete_uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ) (hl : 0 < l)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) (floor : ℝ) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    ∃ L1 L2 : ℝ,0 < L1 ∧ 0 < L2 ∧ floor ≤ min L1 L2 ∧ ∀ r ct : ℝ,
      let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
      let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
      let model := noShiftLocalModel smooth
      Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK r continuousGammaSlice (wadAlphaSlice ω) ∧
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r continuousGammaSlice (wadAlphaSlice ω) L1 L2 ∧
      Assumptions.NuisanceTaylorRemainders μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L2 ∧
      Assumptions.FirstDerivativeChanges μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r ct continuousGammaSlice (wadAlphaSlice ω) L1 := by
  dsimp only
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  let C := 1+4*|u| * (1+B)
  let F1 := 8*C*(1+B)/l^2
  let F2 := 32*C*(1+B)^2/l^3
  let Fdelta := 4*(1+B)^2*(2/l^2+2*C^2/l^4)
  let L1 := 1+|floor|+F1+Fdelta
  let L2 := 1+|floor|+F2
  have hC : 0 < C := by dsimp only [C];positivity
  have hF1 : 0 ≤ F1 := by dsimp only [F1];positivity
  have hF2 : 0 ≤ F2 := by dsimp only [F2];positivity
  have hFd : 0 ≤ Fdelta := by dsimp only [Fdelta];positivity
  refine ⟨L1,L2,by dsimp only [L1];positivity,by dsimp only [L2];positivity,
    le_min (by dsimp only [L1];linarith [le_abs_self floor]) (by dsimp only [L2];linarith [le_abs_self floor]),?_⟩
  intro r ct
  have hAnchor : RepresentsDensity (continuousReference μX) Phat
      (anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat Phat) := by
    simpa [anchoredApplicationDensity] using hp
  let pSelected := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
  let model := noShiftLocalModel {P ∈ laws | ∀ᵐ x ∂μX,
    (fun dy : ℝ × Bool => pSelected P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
  have h := uniform_nuisance_regularity μX l u Cd hl ω hω B hB.le hWeight model Phat _
    (applicationDensity (μX.prod intervalReference) (fun _ => True) (trainingMarginal Phat)) hAnchor normG normK hG hK floor
  exact h.2.2.2 r ct
end Papers.GeneralFunctional.WadUniformNuisanceComponents
