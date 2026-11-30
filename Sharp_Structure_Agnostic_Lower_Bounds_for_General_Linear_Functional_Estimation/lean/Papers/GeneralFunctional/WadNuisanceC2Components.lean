module
public import Papers.GeneralFunctional.WadAlphaMixedComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadNuisanceC2Components
open WadCoefficientComponents WadAlphaFirstComponents WadAlphaMixedComponents

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK); [the quantified membership requirements `∀ d ∈ S, FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hS). Then [The genuine original auxiliary first derivative is linear as an L2 class on every original finite-direction domain](goal).

In notation: `LinearOnDomain S fun d => nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d`. -/
lemma alpha_first_linear {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (S : Set (RawDirection (X × ℝ) Bool))
    (hS : ∀ d ∈ S,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d) :
    LinearOnDomain S (fun d => nuisanceFirst (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d) := by
  have hClass := fun d hd => alpha_first_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d (hS d hd)
  have hMem := fun d hd => alpha_first_value_memLp μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d (hS d hd)
  apply LinearRatioRegularityComponents.linear_on_congr S _ _ hClass
  constructor
  · intro d hd e he _hde
    rw [← AteApplicationComponents.presentationL2_add (μX.prod intervalReference) _ _ (hMem d hd) (hMem e he)]
    apply AteApplicationComponents.presentationL2_congr_ae
    filter_upwards [alpha_numerator_add_ae μX ω d.1 e.1 (hS d hd).2.1 (hS e he).2.1] with z hz
    change alphaFirstValue ω p q (d+e) z=alphaFirstValue ω p q d z+alphaFirstValue ω p q e z
    unfold alphaFirstValue
    rw [show (d+e).1=d.1+e.1 from rfl,denominatorMap.map_add]
    simp only [Pi.add_apply]
    rw [hz]
    ring
  · intro a d hd _had
    rw [← AteApplicationComponents.presentationL2_smul (μX.prod intervalReference) _ a (hMem d hd)]
    apply AteApplicationComponents.presentationL2_congr_ae
    exact ae_of_all _ fun z => by
      change alphaFirstValue ω p q (a • d) z=a*alphaFirstValue ω p q d z
      unfold alphaFirstValue
      rw [show (a • d).1=a • d.1 from rfl,alpha_numerator_smul,denominatorMap.map_smul]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`](hyp:hAd); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [for every `d ∈ S`, measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hS); [membership of `d` in `S`](hyp:hd), [The genuine original mixed derivative is linear in its second direction as an L2 class on the original finite-direction domain](goal). -/
lemma alpha_second_right_linear {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (S : Set (RawDirection (X × ℝ) Bool))
    (hS : ∀ d ∈ S,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (d : RawDirection (X × ℝ) Bool) (hd : d ∈ S) :
    LinearOnDomain S (fun e => nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e) := by
  have hClass := fun e he => alpha_second_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e (hS d hd) (hS e he)
  have hMem := fun e he => alpha_second_value_memLp μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e (hS d hd) (hS e he)
  apply LinearRatioRegularityComponents.linear_on_congr S _ _ hClass
  constructor
  · intro e he f hf _hef
    rw [← AteApplicationComponents.presentationL2_add (μX.prod intervalReference) _ _ (hMem e he) (hMem f hf)]
    apply AteApplicationComponents.presentationL2_congr_ae
    filter_upwards [alpha_numerator_add_ae μX ω e.1 f.1 (hS e he).2.1 (hS f hf).2.1] with z hz
    change alphaSecondValue ω p q d (e+f) z=alphaSecondValue ω p q d e z+alphaSecondValue ω p q d f z
    unfold alphaSecondValue
    rw [show (e+f).1=e.1+f.1 from rfl,denominatorMap.map_add]
    simp only [Pi.add_apply]
    rw [hz]
    ring
  · intro a e he _hae
    rw [← AteApplicationComponents.presentationL2_smul (μX.prod intervalReference) _ a (hMem e he)]
    apply AteApplicationComponents.presentationL2_congr_ae
    exact ae_of_all _ fun z => by
      change alphaSecondValue ω p q d (a • e) z=a*alphaSecondValue ω p q d e z
      unfold alphaSecondValue
      rw [show (a • e).1=a • e.1 from rfl,alpha_numerator_smul,denominatorMap.map_smul]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring

/-- [The full mixed rational coefficient is symmetric in its two directions as a literal function](goal). -/
lemma alpha_second_value_swap {X : Type*} (ω : ℝ → ℝ)
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ) (d e : RawDirection (X × ℝ) Bool) :
    alphaSecondValue ω p q d e=alphaSecondValue ω p q e d := by
  funext z
  unfold alphaSecondValue
  ring

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [the quantified membership and closure requirements `∀ d ∈ S,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hS), and [membership or inclusion `e ∈ S`](hyp:he). Then [The genuine original mixed derivative is linear in its first direction without assuming symmetry of the source rectangle relation](goal).

The conclusion in notation is `LinearOnDomain S fun d => nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e`. -/
lemma alpha_second_left_linear {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (S : Set (RawDirection (X × ℝ) Bool))
    (hS : ∀ d ∈ S,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (e : RawDirection (X × ℝ) Bool) (he : e ∈ S) :
    LinearOnDomain S (fun d => nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e) := by
  have hSwap (d : RawDirection (X × ℝ) Bool) (hd : d ∈ S) :
      nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q d e=
      nuisanceSecond (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q e d := by
    rw [alpha_second_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e (hS d hd) (hS e he),
      alpha_second_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK e d (hS e he) (hS d hd),
      alpha_second_value_swap ω p q d e]
  apply LinearRatioRegularityComponents.linear_on_congr S _ _ hSwap
  exact alpha_second_right_linear μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK S hS e he

/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [for every `d ∈ S`, `d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hS). Then [The complete original auxiliary raw C2 predicate holds with every original finite-direction set and rectangle relation retained](goal). -/
lemma alpha_RawC2At {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model P Q p q)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (S : Set (RawDirection (X × ℝ) Bool))
    (hS : ∀ d ∈ S,FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (rel : RawDirection (X × ℝ) Bool → RawDirection (X × ℝ) Bool → Prop) :
    RawC2At (μX.prod intervalReference) (rawAlpha (wadAlphaSlice ω)) p q S rel := by
  have hMem := (WadOwnerComponents.nuisance_memLp μX p q hAd.2.1.1 l u Cd hl ω hω
    (hAd.2.2.2.mono fun _ hx => hx.1)).2
  refine ⟨hMem,?_,?_,alpha_first_linear μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK S hS,?_,?_⟩
  · intro d hd
    rw [alpha_first_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d (hS d hd)]
    exact alpha_first_at_admissible μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d (hS d hd)
  · intro d hd e he _hRel
    rw [alpha_second_class μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e (hS d hd) (hS e he)]
    exact alpha_mixed_at_admissible μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK d e (hS d hd) (hS e he)
  · intro d hd
    have h := alpha_second_right_linear μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK S hS d hd
    constructor
    · intro e he f hf hef
      exact h.1 e he.1 f hf.1 hef.1
    · intro a e he hae
      exact h.2 a e he.1 hae.1
  · intro e he
    have h := alpha_second_left_linear μX l u Cd hl ω hω model P Q p q hAd normG normK hG hK S hS e he
    constructor
    · intro d hd f hf hdf
      exact h.1 d hd.1 f hf.1 hdf.1
    · intro a d hd had
      exact h.2 a d hd.1 had.1

/-- Assume [positivity of `l`](hyp:hl); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × ℝ) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × ℝ) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [Both complete original WAD nuisance raw C2 predicates hold at every original regular base on the original feasible direction and rectangle domains](goal).

In notation: `Assumptions.NuisanceTwiceDifferentiable μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω)`. -/
lemma nuisances_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd r : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model phat qhat normG normK r continuousGammaSlice (wadAlphaSlice ω) := by
  intro P Q p q hBase
  exact ⟨gamma_at_regular_base μX l u Cd r hl model phat qhat normG normK hG hK P Q p q hBase,
    alpha_RawC2At μX l u Cd hl ω hω model P Q p q hBase.1 normG normK hG hK _ (fun _ hd => hd.1) _⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_nuisances_twice_differentiable in WadNuisanceC2Components; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK). Then [The full original WAD smooth coupled model satisfies both complete original nuisance C2 predicates with its actual selected raw anchor versions](goal). -/
lemma concrete_nuisances_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (l u Cd r : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    Assumptions.NuisanceTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK r continuousGammaSlice (wadAlphaSlice ω) := by
  dsimp only
  exact nuisances_twice_differentiable μX l u Cd r hl ω hω _ _ _ normG normK hG hK
end Papers.GeneralFunctional.WadNuisanceC2Components
