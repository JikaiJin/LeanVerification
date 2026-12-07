module
public import Papers.GeneralFunctional.AteApplicationComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteRatioLinearityComponents
open AteApplicationComponents
-- keep: Currently unused saved-checkpoint/API compatibility endpoint first_ratio_add in AteRatioLinearityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The first ratio coefficient is additive in its numerator and denominator directions](goal). -/
lemma first_ratio_add (n m a b c d : ℝ) :
    ((a+c)*m-n*(b+d))/m^2=(a*m-n*b)/m^2+(c*m-n*d)/m^2 := by ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint first_ratio_smul in AteRatioLinearityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The first rational derivative coefficient is homogeneous in the simultaneous numerator and denominator direction](goal).

In notation: `(t * a * m - n * (t * b)) / m ^ 2 = t * ((a * m - n * b) / m ^ 2)`. -/
lemma first_ratio_smul (n m a b t : ℝ) :
    ((t*a)*m-n*(t*b))/m^2=t*((a*m-n*b)/m^2) := by ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint mixed_ratio_add_left in AteRatioLinearityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The mixed ratio coefficient is additive in its first numerator and denominator directions](goal).

The conclusion in notation is `(2 * n * (bd + bd') * be - (ad + ad') * m * be - ae * m * (bd + bd')) / m ^ 3 = (2 * n * bd * be - ad * m * be - ae * m * bd) / m ^ 3 + (2 * n * bd' * be - ad' * m * be - ae * m * bd') / m ^ 3`. -/
lemma mixed_ratio_add_left (n m ad bd ad' bd' ae be : ℝ) :
    (2*n*(bd+bd')*be-(ad+ad')*m*be-ae*m*(bd+bd'))/m^3=
      (2*n*bd*be-ad*m*be-ae*m*bd)/m^3+(2*n*bd'*be-ad'*m*be-ae*m*bd')/m^3 := by ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint mixed_ratio_smul_left in AteRatioLinearityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The exact identity `(2 * n * (t * bd) * be - t * ad * m * be - ae * m * (t * bd)) / m ^ 3 = t * ((2 * n * bd * be - ad * m * be - ae * m * bd) / m ^ 3)` holds](goal). -/
lemma mixed_ratio_smul_left (n m ad bd ae be t : ℝ) :
    (2*n*(t*bd)*be-(t*ad)*m*be-ae*m*(t*bd))/m^3=
      t*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3) := by ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint mixed_ratio_symmetric in AteRatioLinearityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [The mixed ratio coefficient is symmetric in its two directions](goal). -/
lemma mixed_ratio_symmetric (n m ad bd ae be : ℝ) :
    (2*n*bd*be-ad*m*be-ae*m*bd)/m^3=(2*n*be*bd-ae*m*bd-ad*m*be)/m^3 := by ring

end Papers.GeneralFunctional.AteRatioLinearityComponents

namespace Papers.GeneralFunctional.AteRatioLinearityComponents
/-- Assume [finite Lp membership (`MemLp f 2 μ`)](hyp:hf); [finite Lp membership (`MemLp g 2 μ`)](hyp:hg). Then [Passing two genuine L2 functions to their L2 classes commutes with addition](goal).

In notation: `presentationL2 μ (f + g) = presentationL2 μ f + presentationL2 μ g`. -/
lemma presentationL2_add {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    presentationL2 μ (f+g)=presentationL2 μ f+presentationL2 μ g := by
  rw [presentationL2,dif_pos (hf.add hg),presentationL2,dif_pos hf,presentationL2,dif_pos hg]
  exact MemLp.toLp_add hf hg

/-- Assume [`f` belongs to L`2` under `μ`](hyp:hf). Then [The L2 presentation commutes with real scalar multiplication](goal). -/
lemma presentationL2_smul {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hf : MemLp f 2 μ) (a : ℝ) :
    presentationL2 μ (a • f)=a • presentationL2 μ f := by
  rw [presentationL2,dif_pos (hf.const_smul a),presentationL2,dif_pos hf]
  exact MemLp.toLp_const_smul a hf

-- keep: Currently unused saved-checkpoint/API compatibility endpoint presentationL2_congr in AteRatioLinearityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [finite Lp membership `MemLp f 2 μ`](hyp:hf), and [finite Lp membership `MemLp g 2 μ`](hyp:hg), and [almost-everywhere equality `f =ᵐ[μ] g`](hyp:hAE). Then [Almost-everywhere equal square-integrable raw functions determine the same presentation in L2](goal).

The conclusion in notation is `presentationL2 μ f = presentationL2 μ g`. -/
lemma presentationL2_congr {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hAE : f =ᵐ[μ] g) :
    presentationL2 μ f=presentationL2 μ g := by
  rw [presentationL2,dif_pos hf,presentationL2,dif_pos hg]
  exact MemLp.toLp_congr hf hg hAE

/-- Assume [the family of finite Lp memberships `∀ d ∈ S, MemLp (F d) 2 μ`](hyp:hMem), and [additivity and real homogeneity on the specified function domain (`LinearOnDomain S F`)](hyp:hLin). Then [Mapping the function-valued linear-on-domain family into its selected L2 presentations preserves additivity and real homogeneity on that domain](goal).

The conclusion in notation is `LinearOnDomain S fun d => presentationL2 μ (F d)`. -/
lemma presentationL2_linearOnDomain {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module ℝ E] (μ : Measure X) (S : Set E) (F : E → X → ℝ)
    (hMem : ∀ d ∈ S, MemLp (F d) 2 μ) (hLin : LinearOnDomain S F) :
    LinearOnDomain S (fun d => presentationL2 μ (F d)) := by
  constructor
  · intro d hd e he hde
    change presentationL2 μ (F (d+e))=presentationL2 μ (F d)+presentationL2 μ (F e)
    rw [hLin.1 d hd e he hde]
    exact presentationL2_add μ (F d) (F e) (hMem d hd) (hMem e he)
  · intro a d hd had
    change presentationL2 μ (F (a • d))=a • presentationL2 μ (F d)
    rw [hLin.2 a d hd had]
    exact presentationL2_smul μ (F d) (hMem d hd) a
end Papers.GeneralFunctional.AteRatioLinearityComponents
namespace Papers.GeneralFunctional.AteRatioLinearityComponents
open AteApplicationComponents
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd). Then [The displayed first binary regression coefficient is square integrable](goal).

The conclusion in notation is `MemLp (fun z => (d.1 (z, true) * (p (z, false) + p (z, true)) - p (z, true) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 2) 2 (μX.prod Measure.count)`. -/
lemma binary_rawGamma_first_formula_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    MemLp (fun z : X × Bool =>
        (d.1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*(d.1 (z,false)+d.1 (z,true)))/
          (p (z,false)+p (z,true))^2) 2 (μX.prod (Measure.count : Measure Bool)) := by
  obtain ⟨R,hR,hn,hm,ha,hb,hCoeff⟩ := binary_rawGamma_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  apply ratio_memLp (μX.prod (Measure.count : Measure Bool)) _ _ ((ha.mul hm).sub (hn.mul hb))
    (hm.pow_const 2) (l^2) (2*R^2) (sq_pos_of_pos hl) ?_ ?_
  · filter_upwards [hCoeff] with z hz
    exact pow_le_pow_left₀ hl.le hz.1 2
  · filter_upwards [hCoeff] with z hz
    exact ratio_coefficient_bound _ _ _ _ R hR.le hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd). Then [The first binary regression L2 derivative is the L2 class of its quotient-rule coefficient](goal).

In notation: `nuisanceFirst (μX.prod Measure.count) (rawGamma binaryGammaSlice) p q d = presentationL2 (μX.prod Measure.count) fun z => (d.1 (z, true) * (p (z, false) + p (z, true)) - p (z, true) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 2`. -/
lemma binary_rawGamma_first_class {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d=
      presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z : X × Bool =>
        (d.1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*(d.1 (z,false)+d.1 (z,true)))/
          (p (z,false)+p (z,true))^2) := by
  exact (binary_rawGamma_first μX l u hl model P Q p q hAd normG normK hG hK d hd).deriv
end Papers.GeneralFunctional.AteRatioLinearityComponents
namespace Papers.GeneralFunctional.AteRatioLinearityComponents
open AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [the quantified membership and closure requirements `∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`](hyp:hS). Then [The first L2 derivative of the binary raw regression is additive and real homogeneous on the specified direction domain](goal).

The conclusion in notation is `LinearOnDomain S fun d => nuisanceFirst (μX.prod Measure.count) (rawGamma binaryGammaSlice) p q d`. -/
lemma binary_rawGamma_first_linear {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (S : Set (RawDirection (X × Bool) Bool))
    (hS : ∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    LinearOnDomain S (fun d => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d) := by
  constructor
  · intro d hd e he hde
    change nuisanceFirst _ _ p q (d+e)=nuisanceFirst _ _ p q d+nuisanceFirst _ _ p q e
    rw [binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK (d+e) (hS _ hde),
      binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK d (hS _ hd),binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK e (hS _ he)]
    have hFormula : (fun z : X × Bool => ((d+e).1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*((d+e).1 (z,false)+(d+e).1 (z,true)))/(p (z,false)+p (z,true))^2)=(fun z : X × Bool => (d.1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^2)+(fun z : X × Bool => (e.1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*(e.1 (z,false)+e.1 (z,true)))/(p (z,false)+p (z,true))^2) := by
      funext z
      change (((d.1 (z,true)+e.1 (z,true))*(p (z,false)+p (z,true))-
        p (z,true)*((d.1 (z,false)+e.1 (z,false))+(d.1 (z,true)+e.1 (z,true))))/(p (z,false)+p (z,true))^2)=_
      dsimp only [Pi.add_apply]
      ring
    rw [hFormula]
    exact presentationL2_add _ _ _ (binary_rawGamma_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d (hS _ hd))
      (binary_rawGamma_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK e (hS _ he))
  · intro a d hd had
    change nuisanceFirst _ _ p q (a • d)=a • nuisanceFirst _ _ p q d
    rw [binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK (a • d) (hS _ had),binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK d (hS _ hd)]
    have hFormula : (fun z : X × Bool => ((a • d).1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*((a • d).1 (z,false)+(a • d).1 (z,true)))/(p (z,false)+p (z,true))^2)=a • (fun z : X × Bool => (d.1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^2) := by
      funext z
      change (((a*d.1 (z,true))*(p (z,false)+p (z,true))-
        p (z,true)*(a*d.1 (z,false)+a*d.1 (z,true)))/(p (z,false)+p (z,true))^2)=_
      dsimp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [hFormula]
    exact presentationL2_smul _ _ (binary_rawGamma_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d (hS _ hd)) a
end Papers.GeneralFunctional.AteRatioLinearityComponents