module
public import Papers.GeneralFunctional.AteGammaRegularityComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteAlphaRegularityComponents
open AteApplicationComponents
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd). Then [The displayed first binary auxiliary coefficient is square integrable](goal).

The conclusion in notation is `MemLp (fun z => ((if z.2 = true then 1 else -1) * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true)) * (p (z, false) + p (z, true)) - (if z.2 = true then 1 else -1) * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true)) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 2) 2 (μX.prod Measure.count)`. -/
lemma binary_rawAlpha_first_formula_memLp {X : Type*} [MeasurableSpace X]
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
        (((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))*(p (z,false)+p (z,true))-((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))*(d.1 (z,false)+d.1 (z,true)))/
          (p (z,false)+p (z,true))^2) 2 (μX.prod (Measure.count : Measure Bool)) := by
  obtain ⟨R,hR,hn,hm,ha,hb,hCoeff⟩ := binary_rawAlpha_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  apply ratio_memLp (μX.prod (Measure.count : Measure Bool)) _ _ ((ha.mul hm).sub (hn.mul hb))
    (hm.pow_const 2) (l^2) (2*R^2) (sq_pos_of_pos hl) ?_ ?_
  · filter_upwards [hCoeff] with z hz
    exact pow_le_pow_left₀ hl.le hz.1 2
  · filter_upwards [hCoeff] with z hz
    exact ratio_coefficient_bound _ _ _ _ R hR.le hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd). Then [The first L2 derivative of the binary auxiliary is the L2 class of the quotient-rule coefficient](goal).

In notation: `nuisanceFirst (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q d = presentationL2 (μX.prod Measure.count) fun z => ((if z.2 = true then 1 else -1) * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true)) * (p (z, false) + p (z, true)) - (if z.2 = true then 1 else -1) * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true)) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 2`. -/
lemma binary_rawAlpha_first_class {X : Type*} [MeasurableSpace X]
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
    nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d=
      presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z : X × Bool =>
        (((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))*(p (z,false)+p (z,true))-((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))*(d.1 (z,false)+d.1 (z,true)))/
          (p (z,false)+p (z,true))^2) := by
  let sign := fun z : X × Bool => if z.2 then (1 : ℝ) else -1
  let n := fun z : X × Bool => sign z*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
  let m := fun z : X × Bool => p (z,false)+p (z,true)
  let a := fun z : X × Bool => sign z*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
  let b := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
  obtain ⟨R,hR,hn,hm,ha,hb,hCoeff⟩ := binary_rawAlpha_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hD := hasDerivAt_L2_affine_ratio (μX.prod (Measure.count : Measure Bool)) n m a b hn hm ha hb l R hl hR hCoeff
  have hFn (t : ℝ) : rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)=
      (fun z => (n z+t*a z)/(m z+t*b z)) := binary_rawAlpha_affine_curve p q d t
  have hCurve : (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool))
      (rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))=
      (fun t => presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z => (n z+t*a z)/(m z+t*b z))) := by
    funext t
    exact congrArg (presentationL2 (μX.prod (Measure.count : Measure Bool))) (hFn t)
  rw [← hCurve] at hD
  exact hD.deriv
end Papers.GeneralFunctional.AteAlphaRegularityComponents

namespace Papers.GeneralFunctional.AteAlphaRegularityComponents
open AteApplicationComponents AteGammaRegularityComponents
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK e`)](hyp:he). Then [The displayed mixed binary auxiliary coefficient is square integrable](goal).

The conclusion in notation is `MemLp (fun z => (2 * ((if z.2 = true then 1 else -1) * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true))) * (d.1 (z, false) + d.1 (z, true)) * (e.1 (z, false) + e.1 (z, true)) - (if z.2 = true then 1 else -1) * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true)) * (p (z, false) + p (z, true)) * (e.1 (z, false) + e.1 (z, true)) - (if z.2 = true then 1 else -1) * (e.1 ((z.1, false), false) + e.1 ((z.1, false), true) + e.1 ((z.1, true), false) + e.1 ((z.1, true), true)) * (p (z, false) + p (z, true)) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 3) 2 (μX.prod Measure.count)`. -/
lemma binary_rawAlpha_second_formula_memLp {X : Type*} [MeasurableSpace X]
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
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    MemLp (fun z : X × Bool =>
      (2*((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-
        ((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-
        ((if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3) 2 (μX.prod (Measure.count : Measure Bool)) := by
  obtain ⟨Rd,hRd,hn,hm,had,hbd,hCd⟩ := binary_rawAlpha_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  obtain ⟨Re,hRe,_hn,_hm,hae,hbe,hCe⟩ := binary_rawAlpha_coefficients μX l u hl model P Q p q hAd normG normK hG hK e he
  let R := Rd+Re
  have hR : 0 ≤ R := (add_pos hRd hRe).le
  apply ratio_memLp (μX.prod (Measure.count : Measure Bool)) _ _ (((((hn.const_mul 2).mul hbd).mul hbe).sub ((had.mul hm).mul hbe)).sub ((hae.mul hm).mul hbd)) (hm.pow_const 3)
    (l^3) (4*R^3) (by positivity) ?_ ?_
  · filter_upwards [hCd] with z hz
    exact pow_le_pow_left₀ hl.le hz.1 3
  · filter_upwards [hCd,hCe] with z hz hez
    obtain ⟨_hl,hnR,hmR,hadR,hbdR⟩ := hz
    obtain ⟨_hl',_hn',_hm',haeR,hbeR⟩ := hez
    exact mixed_ratio_coefficient_bound _ _ _ _ _ _ R hR
      (hnR.trans (by dsimp only [R];linarith)) (hmR.trans (by dsimp only [R];linarith))
      (hadR.trans (by dsimp only [R];linarith)) (hbdR.trans (by dsimp only [R];linarith))
      (haeR.trans (by dsimp only [R];linarith)) (hbeR.trans (by dsimp only [R];linarith))

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he). Then [The mixed second L2 derivative of the binary auxiliary is the L2 class of the mixed rational coefficient](goal).

In notation: `nuisanceSecond (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q d e = presentationL2 (μX.prod Measure.count) fun z => (2 * ((if z.2 = true then 1 else -1) * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true))) * (d.1 (z, false) + d.1 (z, true)) * (e.1 (z, false) + e.1 (z, true)) - (if z.2 = true then 1 else -1) * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true)) * (p (z, false) + p (z, true)) * (e.1 (z, false) + e.1 (z, true)) - (if z.2 = true then 1 else -1) * (e.1 ((z.1, false), false) + e.1 ((z.1, false), true) + e.1 ((z.1, true), false) + e.1 ((z.1, true), true)) * (p (z, false) + p (z, true)) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 3`. -/
lemma binary_rawAlpha_second_class {X : Type*} [MeasurableSpace X]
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
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e=
      presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z : X × Bool =>
      (2*((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-
        ((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-
        ((if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3) := by
  exact (binary_rawAlpha_mixed μX l u hl model P Q p q hAd normG normK hG hK d hd e he).2.deriv
end Papers.GeneralFunctional.AteAlphaRegularityComponents

namespace Papers.GeneralFunctional.AteAlphaRegularityComponents
open AteApplicationComponents AteRatioLinearityComponents AteGammaRegularityComponents
set_option maxHeartbeats 10000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [the quantified membership and closure requirements `∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`](hyp:hS). Then [The first L2 derivative of the binary raw auxiliary is additive and real homogeneous on the specified direction domain](goal).

The conclusion in notation is `LinearOnDomain S fun d => nuisanceFirst (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q d`. -/
lemma binary_rawAlpha_first_linear {X : Type*} [MeasurableSpace X]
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
    LinearOnDomain S (fun d => nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d) := by
  let N := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
  let M := fun z : X × Bool => p (z,false)+p (z,true)
  let A := fun (d : RawDirection (X × Bool) Bool) (z : X × Bool) => (if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
  let B := fun (d : RawDirection (X × Bool) Bool) (z : X × Bool) => d.1 (z,false)+d.1 (z,true)
  let F := fun d z => (A d z*M z-N z*B d z)/(M z)^2
  have hClass (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) :
      nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d=
        presentationL2 (μX.prod (Measure.count : Measure Bool)) (F d) :=
    binary_rawAlpha_first_class μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd)
  have hMem (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) : MemLp (F d) 2 (μX.prod (Measure.count : Measure Bool)) :=
    binary_rawAlpha_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd)
  constructor
  · intro d hd e he hde
    change nuisanceFirst _ _ p q (d+e)=nuisanceFirst _ _ p q d+nuisanceFirst _ _ p q e
    rw [hClass (d+e) hde,hClass d hd,hClass e he]
    have hF : F (d+e)=F d+F e := by
      funext z
      dsimp only [F,A,B,M,N]
      simp only [show (d+e).1=d.1+e.1 by rfl,Pi.add_apply]
      ring
    rw [hF]
    exact AteRatioLinearityComponents.presentationL2_add _ _ _ (hMem d hd) (hMem e he)
  · intro a d hd had
    change nuisanceFirst _ _ p q (a • d)=a • nuisanceFirst _ _ p q d
    rw [hClass (a • d) had,hClass d hd]
    have hF : F (a • d)=a • F d := by
      funext z
      dsimp only [F,A,B,M,N]
      simp only [show (a • d).1=a • d.1 by rfl,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hF]
    exact AteRatioLinearityComponents.presentationL2_smul _ _ (hMem d hd) a
end Papers.GeneralFunctional.AteAlphaRegularityComponents

namespace Papers.GeneralFunctional.AteAlphaRegularityComponents
open AteApplicationComponents AteRatioLinearityComponents AteGammaRegularityComponents
set_option maxHeartbeats 10000000 in
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [for every `d ∈ S`, `d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hS). Then [The mixed second derivative class of the raw binary auxiliary is linear in each direction on the specified feasible-direction domain](goal). -/
lemma binary_rawAlpha_second_bilinear {X : Type*} [MeasurableSpace X]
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
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (rel : RawDirection (X × Bool) Bool → RawDirection (X × Bool) Bool → Prop) :
    (∀ d ∈ S, LinearOnDomain {e | e ∈ S ∧ rel d e}
      (fun e => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e)) ∧
    (∀ e ∈ S, LinearOnDomain {d | d ∈ S ∧ rel d e}
      (fun d => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e)) := by
  let F := fun (d e : RawDirection (X × Bool) Bool) (z : X × Bool) =>
    (2*((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-
      ((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-
      ((if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3
  have hClass (d : RawDirection (X × Bool) Bool) (hd : d ∈ S)
      (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e=
        presentationL2 (μX.prod (Measure.count : Measure Bool)) (F d e) :=
    binary_rawAlpha_second_class μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
  have hMem (d : RawDirection (X × Bool) Bool) (hd : d ∈ S)
      (e : RawDirection (X × Bool) Bool) (he : e ∈ S) : MemLp (F d e) 2 (μX.prod (Measure.count : Measure Bool)) :=
    binary_rawAlpha_second_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
  have hSymm (d : RawDirection (X × Bool) Bool) (hd : d ∈ S)
      (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e=
        nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q e d := by
    rw [hClass d hd e he,hClass e he d hd]
    congr 1
    funext z
    dsimp only [F]
    ring
  have hLeft (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      LinearOnDomain S (fun d => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e) := by
    constructor
    · intro d hd f hf hdf
      change nuisanceSecond _ _ p q (d+f) e=nuisanceSecond _ _ p q d e+nuisanceSecond _ _ p q f e
      rw [hClass (d+f) hdf e he,hClass d hd e he,hClass f hf e he]
      have hF : F (d+f) e=F d e+F f e := by
        funext z
        dsimp only [F]
        rw [show (d+f).1=d.1+f.1 by rfl]
        simp only [Pi.add_apply]
        ring
      rw [hF]
      exact AteRatioLinearityComponents.presentationL2_add _ _ _ (hMem d hd e he) (hMem f hf e he)
    · intro a d hd had
      change nuisanceSecond _ _ p q (a • d) e=a • nuisanceSecond _ _ p q d e
      rw [hClass (a • d) had e he,hClass d hd e he]
      have hF : F (a • d) e=a • F d e := by
        funext z
        dsimp only [F]
        rw [show (a • d).1=a • d.1 by rfl]
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      rw [hF]
      exact AteRatioLinearityComponents.presentationL2_smul _ _ (hMem d hd e he) a
  have hRight (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) :
      LinearOnDomain S (fun e => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e) := by
    constructor
    · intro e he f hf hef
      change nuisanceSecond _ _ p q d (e+f)=nuisanceSecond _ _ p q d e+nuisanceSecond _ _ p q d f
      rw [hSymm d hd (e+f) hef,hSymm d hd e he,hSymm d hd f hf]
      exact (hLeft d hd).1 e he f hf hef
    · intro a e he hae
      change nuisanceSecond _ _ p q d (a • e)=a • nuisanceSecond _ _ p q d e
      rw [hSymm d hd (a • e) hae,hSymm d hd e he]
      exact (hLeft d hd).2 a e he hae
  constructor
  · intro d hd
    exact AteGammaRegularityComponents.linearOnDomain_restrict S _ _ (hRight d hd) (fun _ h => h.1)
  · intro e he
    exact AteGammaRegularityComponents.linearOnDomain_restrict S _ _ (hLeft e he) (fun _ h => h.1)
end Papers.GeneralFunctional.AteAlphaRegularityComponents

namespace Papers.GeneralFunctional.AteAlphaRegularityComponents
open AteApplicationComponents AteRatioLinearityComponents AteGammaRegularityComponents
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK). Then [The raw binary auxiliary belongs to L2 under the covariate reference times binary counting measure](goal). -/
lemma binary_rawAlpha_base_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
 :
    MemLp (rawAlpha binaryAlphaSlice p q) 2 (μX.prod (Measure.count : Measure Bool)) := by
  have hZero : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK (0 : RawDirection (X × Bool) Bool) := by
    refine ⟨measurable_const,integrable_zero _ _ _,measurable_const,integrable_zero _ _ _,?_⟩
    change normG (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ (0 : (X × Bool) × Bool → ℝ))+
      normK ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ (0 : X × Bool → ℝ)) < ⊤
    rw [withDensityᵥ_zero,withDensityᵥ_zero,hG.1,hK.1,zero_add]
    exact ENNReal.zero_lt_top
  obtain ⟨δ,hδ,hMem⟩ := (binary_rawAlpha_first_regular μX l u hl model P Q p q hAd normG normK hG hK 0 hZero).1
  have hM := hMem 0 (by simpa using hδ)
  change MemLp (rawAlpha binaryAlphaSlice (Definitions.affineDensity p 0 0) (Definitions.affineDensity q 0 0))
    2 (μX.prod (Measure.count : Measure Bool)) at hM
  have hp0 : Definitions.affineDensity p (0 : (X × Bool) × Bool → ℝ) 0=p := by
    funext o
    simp only [Definitions.affineDensity,zero_mul,add_zero]
  have hq0 : Definitions.affineDensity q (0 : X × Bool → ℝ) 0=q := by
    funext z
    simp only [Definitions.affineDensity,zero_mul,add_zero]
  rwa [hp0,hq0] at hM

set_option maxHeartbeats 10000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [the quantified membership and closure requirements `∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`](hyp:hS). Then [The binary raw auxiliary is square integrable at the base, has L2 first derivatives along S on positive open L2 neighborhoods and ordered mixed derivatives along rel with L2 witnesses and inner derivatives throughout positive open rectangles, and its first derivative is linear on S while its mixed derivative is separately linear on the allowed ordered pairs](goal).

The conclusion in notation is `RawC2At (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q S rel`. -/
lemma binary_rawAlpha_RawC2At {X : Type*} [MeasurableSpace X]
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
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (rel : RawDirection (X × Bool) Bool → RawDirection (X × Bool) Bool → Prop) :
    RawC2At (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q S rel := by
  have hBilin := binary_rawAlpha_second_bilinear μX l u hl model P Q p q hAd normG normK hG hK S hS rel
  refine ⟨binary_rawAlpha_base_memLp μX l u hl model P Q p q hAd normG normK hG hK,?_,?_,
    binary_rawAlpha_first_linear μX l u hl model P Q p q hAd normG normK hG hK S hS,hBilin.1,hBilin.2⟩
  · intro d hd
    exact binary_rawAlpha_first_regular μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd)
  · intro d hd e he _hRel
    exact binary_rawAlpha_mixed_regular μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)

/-- Assume [positivity `0 < l`](hyp:hl), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK). Then [The binary nuisance pair is twice differentiable on the specified raw feasible domain](goal).

The conclusion in notation is `Assumptions.NuisanceTwiceDifferentiable μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r binaryGammaSlice binaryAlphaSlice`. -/
lemma binary_nuisances_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ) :
    Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r binaryGammaSlice binaryAlphaSlice := by
  intro P Q p q hBase
  constructor
  · exact AteGammaRegularityComponents.binary_rawGamma_RawC2At μX l u hl model P Q p q hBase.1 normG normK hG hK
      _ (fun _ hd => hd.1) _
  · exact binary_rawAlpha_RawC2At μX l u hl model P Q p q hBase.1 normG normK hG hK
      _ (fun _ hd => hd.1) _
end Papers.GeneralFunctional.AteAlphaRegularityComponents
