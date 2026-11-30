module
public import Papers.GeneralFunctional.DsTargetSliceComponents
public import Papers.GeneralFunctional.AttTargetRegularityComponents
public import Papers.GeneralFunctional.DsUniformNuisanceComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.DsTargetRegularityComponents

universe v

/-- [The original DS target slice equals its exact signed weighted two-parameter binary ratio at every raw point,including zero denominators and physical target perturbations](goal). -/
lemma target_slice_two_parameter_curve {X : Type*}
    (f₁ f₂ : X → ℝ) (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) Bool) (s t : ℝ) (x : X) :
    DsTargetSliceComponents.dsTargetSlice f₁ f₂ x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2 =
    (f₂ x-f₁ x)*((p ((x,PUnit.unit),true)+s*d.1 ((x,PUnit.unit),true)+t*e.1 ((x,PUnit.unit),true))/
      ((p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true))+
        s*(d.1 ((x,PUnit.unit),false)+d.1 ((x,PUnit.unit),true))+
        t*(e.1 ((x,PUnit.unit),false)+e.1 ((x,PUnit.unit),true)))) := by
  simp only [DsTargetSliceComponents.dsTargetSlice,Definitions.ConditionalDensitySlices,dsGammaSlice,Definitions.twoParameterDensity]
  have hDen : (p ((x,PUnit.unit),false)+s*d.1 ((x,PUnit.unit),false)+t*e.1 ((x,PUnit.unit),false))+
      (p ((x,PUnit.unit),true)+s*d.1 ((x,PUnit.unit),true)+t*e.1 ((x,PUnit.unit),true)) =
      (p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true))+
        s*(d.1 ((x,PUnit.unit),false)+d.1 ((x,PUnit.unit),true))+
        t*(e.1 ((x,PUnit.unit),false)+e.1 ((x,PUnit.unit),true)) := by ring
  rw [hDen,mul_comm]

/-- Assume [positivity `0 < l`](hyp:hl), and [measurability of `f₁`](hyp:hf₁), and [measurability of `f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e`)](hyp:he). Then [Original admissibility and finite direction norms give one covariate full-measure set of bounded coefficients before all path parameters](goal).

The conclusion in notation is `∃ R, 0 < R ∧ ∀ᵐ (x : X) ∂μX, 2 * l ≤ p ((x, PUnit.unit), false) + p ((x, PUnit.unit), true) ∧ |p ((x, PUnit.unit), true)| ≤ R ∧ |p ((x, PUnit.unit), false) + p ((x, PUnit.unit), true)| ≤ R ∧ |f₂ x - f₁ x| ≤ R ∧ |d.1 ((x, PUnit.unit), true)| ≤ R ∧ |d.1 ((x, PUnit.unit), false) + d.1 ((x, PUnit.unit), true)| ≤ R ∧ |e.1 ((x, PUnit.unit), true)| ≤ R ∧ |e.1 ((x, PUnit.unit), false) + e.1 ((x, PUnit.unit), true)| ≤ R ∧ |0| ≤ R ∧ |0| ≤ R`. -/
lemma target_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    ∃ R : ℝ,0 < R ∧ ∀ᵐ x ∂μX,
      2*l ≤ p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true) ∧
      |p ((x,PUnit.unit),true)| ≤ R ∧ |p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true)| ≤ R ∧ |f₂ x-f₁ x| ≤ R ∧
      |d.1 ((x,PUnit.unit),true)| ≤ R ∧ |d.1 ((x,PUnit.unit),false)+d.1 ((x,PUnit.unit),true)| ≤ R ∧
      |e.1 ((x,PUnit.unit),true)| ≤ R ∧ |e.1 ((x,PUnit.unit),false)+e.1 ((x,PUnit.unit),true)| ≤ R ∧
      |(0 : ℝ)| ≤ R ∧ |(0 : ℝ)| ≤ R := by
  let C := 1+2*|u|+2*CF
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) normG normK e
  let R := 1+C+2*Nd+2*Ne
  have hCF : 0 < CF := hKnown.1
  have hC : 0 < C := by dsimp only [C];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hR : 0 < R := by dsimp only [R];positivity
  obtain ⟨_hn,_hm,_ha,_hb,hcd⟩ := DsUniformNuisanceComponents.separate_coefficients μX false l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d hd
  obtain ⟨_hn',_hm',_ha',_hb',hce⟩ := DsUniformNuisanceComponents.separate_coefficients μX false l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK e he
  refine ⟨R,hR,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hcd,Measure.ae_ae_of_ae_prod hce] with x hdx hex
  have gd := Measure.ae_count_iff.mp hdx PUnit.unit
  have ge := Measure.ae_count_iff.mp hex PUnit.unit
  have hCR : C ≤ R := by dsimp only [R];linarith
  have hDR : 2*Nd ≤ R := by dsimp only [R];linarith
  have hER : 2*Ne ≤ R := by dsimp only [R];linarith
  have hW : |f₂ x-f₁ x| ≤ R := (abs_sub _ _).trans (by
    have hh := hKnown.2 x
    dsimp only [R,C]
    linarith [hh.1,hh.2,abs_nonneg u])
  exact ⟨gd.1,gd.2.1.trans hCR,gd.2.2.1.trans hCR,hW,
    gd.2.2.2.1.trans hDR,gd.2.2.2.2.trans hDR,ge.2.2.2.1.trans hER,ge.2.2.2.2.trans hER,
    by simpa only [abs_zero] using hR.le,by simpa only [abs_zero] using hR.le⟩

/-- Assume [`l` is positive](hyp:hl); [`f₁` is measurable](hyp:hf₁); [`f₂` is measurable](hyp:hf₂); [`f₁ f₂` have absolute values bounded by the positive constant `CF`](hyp:hKnown); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK`](hyp:he). Then [The exact original DS slice family has measurable value and derivative sections,actual first and mixed derivatives,and three integrable envelopes on one common positive rectangle](goal). -/
lemma slice_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × Bool → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure Bool) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    let F := fun s t x => (DsTargetSliceComponents.dsTargetSlice f₁ f₂) x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
    ∃ δ : ℝ, 0 < δ ∧ ∃ B₀ B₁ B₂ : X → ℝ,
      Integrable B₀ μX ∧ Integrable B₁ μX ∧ Integrable B₂ μX ∧
      (∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μX) ∧
      (∀ᵐ x ∂μX, ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t)
          (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
        |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
        |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) := by
  obtain ⟨R,hR,hCoeff⟩ := target_coefficients μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hAd normG normK hG hK d e hd he
  have hpc (y : Bool) : Measurable (fun x : X => p ((x,PUnit.unit),y)) :=
    hAd.2.1.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hdc (y : Bool) : Measurable (fun x : X => d.1 ((x,PUnit.unit),y)) :=
    hd.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hec (y : Bool) : Measurable (fun x : X => e.1 ((x,PUnit.unit),y)) :=
    he.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  dsimp only
  simp_rw [target_slice_two_parameter_curve]
  have hData := AttTargetRegularityComponents.weighted_ratio_rectangle_data μX
    (fun x => p ((x,PUnit.unit),true))
    (fun x => p ((x,PUnit.unit),false)+p ((x,PUnit.unit),true)) (fun x => f₂ x-f₁ x)
    (fun x => d.1 ((x,PUnit.unit),true))
    (fun x => d.1 ((x,PUnit.unit),false)+d.1 ((x,PUnit.unit),true))
    (fun x => e.1 ((x,PUnit.unit),true))
    (fun x => e.1 ((x,PUnit.unit),false)+e.1 ((x,PUnit.unit),true))
    (fun _ => 0) (fun _ => 0)
    (hpc true) ((hpc false).add (hpc true)) (hf₂.sub hf₁) (hdc true) ((hdc false).add (hdc true))
    (hec true) ((hec false).add (hec true)) measurable_const measurable_const R (2*l) hR (by positivity) hCoeff
  simpa only [mul_zero,add_zero] using hData

/-- With [strict positivity of `l`](hyp:hl); [measurability of `f₁`](hyp:hf₁); [measurability of `f₂`](hyp:hf₂); [one positive constant bounding both known densities in absolute value for `f₁ f₂ CF`](hyp:hKnown); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [The complete original DS dominated slice-differentiation predicate holds at every regular base and original feasible rectangle](goal). -/
lemma slice_differentiation_under_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u CF : ℝ) (hl : 0 < l)
    (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    (phatRaw : (X × PUnit.{v+1}) × Bool → ℝ) (qhatRaw : X × PUnit.{v+1} → ℝ)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) (r : ℝ) :
    Assumptions.SliceDifferentiationUnderIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r (DsTargetSliceComponents.dsTargetSlice f₁ f₂) := by
  intro P Q p q hBase d e hd he hRect
  obtain ⟨δ,hδ,B₀,B₁,B₂,hB₀,hB₁,hB₂,hMeas,hAE⟩ :=
    slice_rectangle_data μX l u CF hl f₁ f₂ hf₁ hf₂ hKnown model P Q p q hBase.1 normG normK hG hK d e hd.1 he.1
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
  refine ⟨min a δ,min b δ,lt_min ha hδ,lt_min hb hδ,?_,B₀,B₁,B₂,hB₀,hB₁,hB₂,?_,?_⟩
  · intro s t hs ht
    exact hPresented s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · intro s t hs ht
    exact hMeas s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact hAE.mono fun x hx => fun s t hs ht => hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))

/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, χ PQ.1 PQ.2 = ψ PQ.1 PQ.2`](hyp:hEq); [twice differentiability of the target along admissible density paths (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK ψ r`)](hyp:hC2). Then [Equality of two targets on the actual model transfers their original statistical twice-differentiability predicate through nearby admitted probability-law paths](goal).

In notation: `Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK χ r`. -/
lemma target_C2_congr_on_model {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (r : ℝ) (χ ψ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hEq : ∀ PQ ∈ model,χ PQ.1 PQ.2=ψ PQ.1 PQ.2)
    (hC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK ψ r) :
    Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK χ r := by
  intro P Q p q hBase
  obtain ⟨hFirst,hSecond⟩ := hC2 P Q p q hBase
  constructor
  · intro d hd
    obtain ⟨c,hc,hSegment⟩ := hd.2
    have hRect := Case1GapComponents.regular_segment_diagonal_rectangle μ₁ μ₂ μW M model P Q phat p qhat q d r c hc hSegment
    obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
    have heq : (fun t => χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) =ᶠ[𝓝 0]
        (fun t => ψ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) := by
      filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
      have hAd := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d d a b 0 t hPresented
        (by simpa using ha.le) (abs_lt.mpr ht).le
      simpa only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] using hEq _ hAd.1
    have hPath := (hFirst d hd).congr_of_eventuallyEq heq
    exact hPath.differentiableAt.hasDerivAt
  · intro d₀ hd₀ d₁ hd₁ hRect
    have hOriginal := hSecond d₀ hd₀ d₁ hd₁ hRect
    obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
    have heq : (fun s => deriv (fun t => χ
        (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
        (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0) =ᶠ[𝓝 0]
      (fun s => deriv (fun t => ψ
        (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
        (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0) := by
      filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
      have hAd := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model P Q p q d₀ d₁ a b s t hPresented
        (abs_lt.mpr hs).le (abs_lt.mpr ht).le
      exact hEq _ hAd.1
    have hPath := hOriginal.congr_of_eventuallyEq heq
    exact hPath.differentiableAt.hasDerivAt

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat`](hyp:hAnchor), and [positivity `0 < l`](hyp:hl), and [the density representation `RepresentsDensity μX F₁ f₁`](hyp:hf₁), and [the density representation `RepresentsDensity μX F₂ f₂`](hyp:hf₂), and [one positive constant bounding the absolute values of both known functions everywhere (`Assumptions.DsKnownDensitiesBounded f₁ f₂ CF`)](hyp:hKnown), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK). Then [The full original lifted DS model has dominated slice differentiation and twice differentiability of the actual DsTarget,with the original signed statistical derivative operators](goal).

The conclusion in notation is `have model := absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat rModel l u) trainingMarginal; have p := absentPresentation μX Measure.count (fun x => True) Phat phat; have q := applicationDensity (μX.prod Measure.count) fun x => True; have χ := fun P _Q => Definitions.DsTarget μX (dropAbsentLaw P) F₁ F₂; Assumptions.SliceDifferentiationUnderIntegral μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK rReg (DsTargetSliceComponents.dsTargetSlice f₁ f₂) ∧ Assumptions.TargetTwiceDifferentiable μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK χ rReg`. -/
lemma concrete_ds_slice_and_target_C2 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (rModel l u CF rReg : ℝ) (hl : 0 < l)
    (F₁ F₂ : ProbabilityMeasure X) (f₁ f₂ : X → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (hKnown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) :
    let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat rModel l u) trainingMarginal
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
    let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let χ := fun P (_Q : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw P) F₁ F₂
    Assumptions.SliceDifferentiationUnderIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat)))
      normG normK rReg (DsTargetSliceComponents.dsTargetSlice f₁ f₂) ∧
    Assumptions.TargetTwiceDifferentiable μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK χ rReg := by
  dsimp only
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) := absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat rModel l u) trainingMarginal
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat
  let q : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
  have hDom := slice_differentiation_under_integral μX l u CF hl f₁ f₂ hf₁.1 hf₂.1 hKnown model
    (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK hG hK rReg
  obtain ⟨hRep,hActual⟩ := DsTargetSliceComponents.concrete_ds_target_slice_and_agreement μX Phat phat hAnchor rModel l u CF hl F₁ F₂ f₁ f₂ hf₁ hf₂ hKnown
  have hC2 := TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK rReg
    (DsRieszComponents.globalShiftMap μX f₁ f₂) (fun P => Definitions.selectedGamma dsGammaSlice (p P))
    (DsTargetSliceComponents.dsTargetSlice f₁ f₂) hRep hDom
  exact ⟨hDom,target_C2_congr_on_model μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    {h | ∀ o,l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (trainingMarginal Phat))) normG normK rReg
    (fun P (_Q : ProbabilityMeasure (X × PUnit.{v+1})) => Definitions.DsTarget μX (dropAbsentLaw P) F₁ F₂)
    (Definitions.CsTargetFunctional (DsRieszComponents.globalShiftMap μX f₁ f₂) (fun P => Definitions.selectedGamma dsGammaSlice (p P))) hActual hC2⟩

end Papers.GeneralFunctional.DsTargetRegularityComponents
