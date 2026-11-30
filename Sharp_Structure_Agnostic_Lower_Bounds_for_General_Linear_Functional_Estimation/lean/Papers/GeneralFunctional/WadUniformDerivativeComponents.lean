module
public import Papers.GeneralFunctional.WadNuisanceC2Components
public import Papers.GeneralFunctional.LinearRatioUniformComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadUniformDerivativeComponents
open WadCoefficientComponents WadAlphaFirstComponents WadAlphaMixedComponents

/-- Assume [`l` is positive](hyp:hl); [`B` is nonnegative](hyp:hB); [for every `v`, `|derivWithin ω (Set.Icc 0 1) v|` is at most `B`](hyp:hWeight); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd). Then [Original raw bases have base-only coefficient caps while every finite direction retains its own homogeneous norm factor](goal). -/
lemma separate_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    let C := 1+4*|u| * (1+B)
    let D := 2*(1+B)*rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    ∀ᵐ z ∂μX.prod intervalReference,l ≤ denominatorMap (p,q) z ∧
      |gammaNumerator (p,q) z| ≤ C ∧ |alphaNumerator ω p z| ≤ C ∧ |denominatorMap (p,q) z| ≤ C ∧
      |gammaNumerator d z| ≤ D ∧ |alphaNumerator ω d.1 z| ≤ D ∧ |denominatorMap d z| ≤ D := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  dsimp only
  let C := 1+4*|u| * (1+B)
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let D := 2*(1+B)*N
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX intervalReference
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hg := Case1FeasibilityComponents.ae_abs_of_top_bound (continuousReference μX) d.1 N hN hNorm.1
  have hCells := (Measure.ae_ae_of_ae_prod hg).mono fun _ h => Measure.ae_count_iff.mp h
  have hSum : ∀ᵐ z ∂μX.prod intervalReference,|d.1 (z,false)+d.1 (z,true)| ≤ 2*N :=
    hCells.mono fun z hz => (abs_add_le _ _).trans (by linarith [hz false,hz true])
  have hFibres := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (Measure.ae_ae_of_ae_prod hSum)
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
    (hAd.2.2.2.mono fun _ hx => hx.1)
  have hDose := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ v ∂intervalReference,v ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [hCells,hFibres,hSlices,hDose] with z hdz hInt hs hdin
  change (fun dy : ℝ × Bool => p ((z.1,dy.1),dy.2)) ∈ wadSliceClass l u Cd at hs
  have hm := WadSliceComponents.slice_marginal_bounds _ l u Cd hs z.2 hdin
  have ht := hs.2 z.2 hdin true
  have hi := WadSliceComponents.slice_marginal_integral_bounds _ l u Cd hs
  dsimp only at hm ht hi
  have hmpos : 0 < p (z,false)+p (z,true) := hl.trans_le hm.1
  have hIpos : 0 < ∫ v in (0 : ℝ)..1,p ((z.1,v),false)+p ((z.1,v),true) := hl.trans_le hi.1
  have hid := interval_abs_bound (fun v => d.1 ((z.1,v),false)+d.1 ((z.1,v),true)) (2*N) hInt
  refine ⟨hm.1,?_,?_,?_,?_,?_,?_⟩
  · change |p (z,true)| ≤ C
    rw [abs_of_nonneg (by linarith [ht.1])]
    dsimp only [C]
    nlinarith [ht.2.1,le_abs_self u,abs_nonneg u,mul_nonneg (abs_nonneg u) hB]
  · change |-derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,p ((z.1,v),false)+p ((z.1,v),true))| ≤ C
    rw [abs_mul,abs_neg,abs_of_pos hIpos]
    calc
      _ ≤ B*(4*|u|) := mul_le_mul (hWeight z.2) (hi.2.trans (by linarith [le_abs_self u])) hIpos.le hB
      _ ≤ C := by dsimp only [C];nlinarith [abs_nonneg u]
  · change |p (z,false)+p (z,true)| ≤ C
    rw [abs_of_pos hmpos]
    dsimp only [C]
    nlinarith [hm.2,le_abs_self u,abs_nonneg u,mul_nonneg (abs_nonneg u) hB]
  · change |d.1 (z,true)| ≤ D
    exact (hdz true).trans (by dsimp only [D];nlinarith [mul_nonneg hB hN])
  · change |-derivWithin ω (Set.Icc 0 1) z.2*(∫ v in (0 : ℝ)..1,d.1 ((z.1,v),false)+d.1 ((z.1,v),true))| ≤ D
    rw [abs_mul,abs_neg]
    exact (mul_le_mul (hWeight z.2) hid (abs_nonneg _) hB).trans (by dsimp only [D];nlinarith)
  · change |d.1 (z,false)+d.1 (z,true)| ≤ D
    exact (abs_add_le _ _).trans (by dsimp only [D];nlinarith [hdz false,hdz true,mul_nonneg hB hN])

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd). Then [The genuine first statistical representative agrees almost everywhere with its proved actual auxiliary coefficient](goal).

The conclusion in notation is `l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d =ᵐ[μX.prod intervalReference] WadAlphaFirstComponents.alphaFirstValue ω p q d`. -/
lemma alpha_first_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d=ᵐ[μX.prod intervalReference] alphaFirstValue ω p q d := by
  change (nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d : X × ℝ → ℝ)=ᵐ[_] _
  rw [alpha_first_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d hd]
  exact AteUniformBoundsComponents.presentationL2_ae_of_memLp _ _
    (alpha_first_value_memLp μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d hd)

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`](hyp:hAd); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK e`](hyp:he), [The genuine mixed statistical representative agrees almost everywhere with the full actual auxiliary coefficient](goal). -/
lemma alpha_second_representation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    l2Second (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e=ᵐ[μX.prod intervalReference] alphaSecondValue ω p q d e := by
  change (nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e : X × ℝ → ℝ)=ᵐ[_] _
  rw [alpha_second_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e hd he]
  exact AteUniformBoundsComponents.presentationL2_ae_of_memLp _ _
    (alpha_second_value_memLp μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e hd he)

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [nonnegativity `0 ≤ B`](hyp:hB), and [the quantified bounds and implications `∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`)](hyp:hd), and [absolute continuity `ν ≪ μX.prod intervalReference`](hyp:hAC). Then [The sum of both actual first derivative norms is bounded by one original direction-norm factor under every dominated measure](goal).

The conclusion in notation is `have C := 1 + 4 * |u| * (1 + B); have N := rawDirectionNorm μX intervalReference Measure.count normG normK d; eLpNorm (l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d) ⊤ ν + eLpNorm (l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d) ⊤ ν ≤ ENNReal.ofReal (8 * C * (1 + B) / l ^ 2 * N)`. -/
lemma first_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (ν : Measure (X × ℝ)) (hAC : ν ≪ μX.prod intervalReference) :
    let C := 1+4*|u| * (1+B)
    let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    eLpNorm (l2First (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d) ⊤ ν+
      eLpNorm (l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d) ⊤ ν ≤
        ENNReal.ofReal ((8*C*(1+B)/l^2)*N) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  dsimp only
  let C := 1+4*|u| * (1+B)
  let N := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
  let D := 2*(1+B)*N
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D];positivity
  have hc := separate_coefficients μX l u Cd hl ω B hB hWeight model P Q p q hAd normG normK hG hK d hd
  obtain ⟨_Rb,_hRb,hn,hm,_hBase⟩ := gamma_base_coefficients μX p q hAd.2.1.1 l u Cd hl
    (hAd.2.2.2.mono fun _ hx => hx.1)
  obtain ⟨_Rd,_hRd,ha,hb,_hDir⟩ := gamma_direction_coefficients μX normG normK hG hK d hd
  have hγ := LinearRatioUniformComponents.first_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d hn hm ha hb l C D hl hC hD
    (hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1⟩)
    (hc.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  rw [gamma_ratio_formula] at hγ
  have hα : eLpNorm (l2First (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d) ⊤ ν ≤
      ENNReal.ofReal ((2*C/l^2)*D) := by
    have hRep := alpha_first_representation μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d hd
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hRep.filter_mono hAC.ae_le,hc.filter_mono hAC.ae_le] with z hrep hz
    rw [Real.norm_eq_abs,hrep]
    exact AteUniformBoundsComponents.first_ratio_homogeneous_bound _ _ _ _ C D l hl
      hz.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [D]
  ring

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [nonnegativity of `B`](hyp:hB); [for every `(v : ℝ)`, the bound `|derivWithin ω (Icc 0 1) v| ≤ B`](hyp:hWeight); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`](hyp:hAd); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK e`](hyp:he); [absolute continuity of `ν` with respect to `(μX.prod intervalReference)`](hyp:hAC), [The sum of both actual mixed derivative norms retains the product of the two independent original direction-norm factors](goal). -/
lemma second_derivative_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e)
    (ν : Measure (X × ℝ)) (hAC : ν ≪ μX.prod intervalReference) :
    let C := 1+4*|u| * (1+B)
    let Nd := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX intervalReference (Measure.count : Measure Bool) normG normK e
    eLpNorm (l2Second (μX.prod intervalReference) (rawGamma continuousGammaSlice) p q d e) ⊤ ν+
      eLpNorm (l2Second (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e) ⊤ ν ≤
        ENNReal.ofReal ((32*C*(1+B)^2/l^3)*Nd*Ne) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  dsimp only
  let C := 1+4*|u| * (1+B)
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
  obtain ⟨_Rb,_hRb,hn,hm,_hBase⟩ := gamma_base_coefficients μX p q hAd.2.1.1 l u Cd hl
    (hAd.2.2.2.mono fun _ hx => hx.1)
  obtain ⟨_Rd,_hRd,had,hbd,_hDir⟩ := gamma_direction_coefficients μX normG normK hG hK d hd
  obtain ⟨_Re,_hRe,hae,hbe,_hComp⟩ := gamma_direction_coefficients μX normG normK hG hK e he
  have hγ := LinearRatioUniformComponents.second_bound (μX.prod intervalReference) ν hAC
    gammaNumerator denominatorMap p q d e hn hm had hbd hae hbe l C D E hl hC hD hE
    (hcd.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1⟩)
    (hcd.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩)
    (hce.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  rw [gamma_ratio_formula] at hγ
  have hα : eLpNorm (l2Second (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e) ⊤ ν ≤
      ENNReal.ofReal ((4*C/l^3)*D*E) := by
    have hRep := alpha_second_representation μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e hd he
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hRep.filter_mono hAC.ae_le,hcd.filter_mono hAC.ae_le,hce.filter_mono hAC.ae_le] with z hrep hz hez
    rw [Real.norm_eq_abs,hrep]
    exact AteUniformBoundsComponents.mixed_ratio_homogeneous_bound _ _ _ _ _ _ C D E l hl
      hz.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2 hez.2.2.2.2.2.1 hez.2.2.2.2.2.2
  apply (add_le_add hγ hα).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [D,E]
  ring

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [nonnegativity of `B`](hyp:hB); [the quantified bounds `∀ (v : ℝ), |derivWithin ω (Set.Icc 0 1) v| ≤ B`](hyp:hWeight); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hAnchor); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [The complete original nuisance derivative-bound predicate holds under the fixed actual anchor marginal with constants fixed before every radius](goal).

In notation: `have C := 1 + 4 * |u| * (1 + B); ∀ (r : ℝ), Assumptions.NuisanceDerivativesBounded μX intervalReference Measure.count (wadSliceClass l u Cd) model Phat phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω) (8 * C * (1 + B) / l ^ 2) (32 * C * (1 + B) ^ 2 / l ^ 3)`. -/
lemma derivatives_bounded {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (B : ℝ) (hB : 0 ≤ B) (hWeight : ∀ v,|derivWithin ω (Set.Icc 0 1) v| ≤ B)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let C := 1+4*|u| * (1+B)
    ∀ r : ℝ,Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Phat phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω)
      (8*C*(1+B)/l^2) (32*C*(1+B)^2/l^3) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod intervalReference)
    (Measure.count : Measure Bool) Phat phat hAnchor
  have hAC : (trainingMarginal Phat : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  dsimp only
  intro r P Q p q hBase
  constructor
  · intro d hd
    exact first_derivative_bounds μX l u Cd hl ω hω B hB hWeight model P Q p q hBase.1
      normG normK hG hK d hd.1 (trainingMarginal Phat : Measure (X × ℝ)) hAC
  · intro d e hd he _hRel
    exact second_derivative_bounds μX l u Cd hl ω hω B hB hWeight model P Q p q hBase.1
      normG normK hG hK d e hd.1 he.1 (trainingMarginal Phat : Measure (X × ℝ)) hAC

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_derivatives_bounded in WadUniformDerivativeComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [One pair of positive constants bounds both original nuisance derivatives for every radius on the actual WAD smooth coupled model](goal). -/
lemma concrete_derivatives_bounded {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ) (hl : 0 < l)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    ∃ L1 L2 : ℝ,0 < L1 ∧ 0 < L2 ∧ ∀ r : ℝ,
      let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
      let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
      let model := noShiftLocalModel smooth
      Assumptions.NuisanceDerivativesBounded μX intervalReference (Measure.count : Measure Bool)
        (wadSliceClass l u Cd) model Phat (p Phat) (q (trainingMarginal Phat)) normG normK r
        continuousGammaSlice (wadAlphaSlice ω) L1 L2 := by
  dsimp only
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  let C := 1+4*|u| * (1+B)
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨8*C*(1+B)/l^2,32*C*(1+B)^2/l^3,by positivity,by positivity,?_⟩
  intro r
  have hAnchor : RepresentsDensity (continuousReference μX) Phat
      (anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat Phat) := by
    simpa [anchoredApplicationDensity] using hp
  exact derivatives_bounded μX l u Cd hl ω hω B hB.le hWeight _ Phat _ _ hAnchor normG normK hG hK r
end Papers.GeneralFunctional.WadUniformDerivativeComponents
