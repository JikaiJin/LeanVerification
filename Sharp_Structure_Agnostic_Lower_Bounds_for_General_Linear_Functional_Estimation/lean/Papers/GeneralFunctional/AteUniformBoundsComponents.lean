module
public import Papers.GeneralFunctional.AteAlphaRegularityComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteUniformBoundsComponents
open AteApplicationComponents
/-- Assume [`|n|` is at most `B`](hyp:hn); [`|m|` is at most `B`](hyp:hm); [`|a|` is at most `D`](hyp:ha); [`|b|` is at most `D`](hyp:hb). Then [The first ratio numerator has absolute value at most `2 * B * D`](goal). -/
lemma first_ratio_numerator_bound (n m a b B D : ℝ)
    (hn : |n| ≤ B) (hm : |m| ≤ B) (ha : |a| ≤ D) (hb : |b| ≤ D) :
    |a*m-n*b| ≤ 2*B*D := by
  have hB : 0 ≤ B := (abs_nonneg n).trans hn
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  have h₁ : |a*m| ≤ D*B := by rw [abs_mul];exact mul_le_mul ha hm (abs_nonneg _) hD
  have h₂ : |n*b| ≤ B*D := by rw [abs_mul];exact mul_le_mul hn hb (abs_nonneg _) hB
  exact (abs_sub _ _).trans (by nlinarith)

/-- With [strict positivity of `l`](hyp:hl); [the bound `l ≤ m`](hyp:hmLower); [the bound `|n| ≤ B`](hyp:hn); [the bound `|m| ≤ B`](hyp:hm); [the bound `|a| ≤ D`](hyp:ha); [the bound `|b| ≤ D`](hyp:hb), [The bound `|(a * m - n * b) / m ^ 2| ≤ 2 * B / l ^ 2 * D` holds](goal). -/
lemma first_ratio_homogeneous_bound (n m a b B D l : ℝ) (hl : 0 < l)
    (hmLower : l ≤ m) (hn : |n| ≤ B) (hm : |m| ≤ B) (ha : |a| ≤ D) (hb : |b| ≤ D) :
    |(a*m-n*b)/m^2| ≤ (2*B/l^2)*D := by
  have hB : 0 ≤ B := (abs_nonneg n).trans hn
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  have hmPos : 0 < m := hl.trans_le hmLower
  have hPow : l^2 ≤ m^2 := pow_le_pow_left₀ hl.le hmLower 2
  calc
    |(a*m-n*b)/m^2| = |a*m-n*b|/m^2 := by rw [abs_div,abs_pow,abs_of_pos hmPos]
    _ ≤ (2*B*D)/m^2 := div_le_div_of_nonneg_right (first_ratio_numerator_bound n m a b B D hn hm ha hb) (sq_nonneg m)
    _ ≤ (2*B*D)/l^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
    _ = (2*B/l^2)*D := by ring

/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `l ≤ m`](hyp:hmLower); [the numerical bounds `|n| ≤ B`](hyp:hn); [the numerical bounds `|m| ≤ B`](hyp:hm); [the numerical bounds `|ad| ≤ D`](hyp:had); [the numerical bounds `|bd| ≤ D`](hyp:hbd); [the numerical bounds `|ae| ≤ E`](hyp:hae); [the numerical bounds `|be| ≤ E`](hyp:hbe). Then [The absolute mixed rational coefficient is bounded by the product of the two direction caps times the explicit base-dependent constant](goal).

In notation: `|(2 * n * bd * be - ad * m * be - ae * m * bd) / m ^ 3| ≤ 4 * B / l ^ 3 * D * E`. -/
lemma mixed_ratio_homogeneous_bound (n m ad bd ae be B D E l : ℝ) (hl : 0 < l)
    (hmLower : l ≤ m) (hn : |n| ≤ B) (hm : |m| ≤ B)
    (had : |ad| ≤ D) (hbd : |bd| ≤ D) (hae : |ae| ≤ E) (hbe : |be| ≤ E) :
    |(2*n*bd*be-ad*m*be-ae*m*bd)/m^3| ≤ (4*B/l^3)*D*E := by
  have hB : 0 ≤ B := (abs_nonneg n).trans hn
  have hD : 0 ≤ D := (abs_nonneg ad).trans had
  have hE : 0 ≤ E := (abs_nonneg ae).trans hae
  have h₁ : |n*bd*be| ≤ B*D*E := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hn hbd (abs_nonneg _) hB) hbe (abs_nonneg _) (by positivity)
  have h₂ : |ad*m*be| ≤ D*B*E := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul had hm (abs_nonneg _) hD) hbe (abs_nonneg _) (by positivity)
  have h₃ : |ae*m*bd| ≤ E*B*D := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hae hm (abs_nonneg _) hE) hbd (abs_nonneg _) (by positivity)
  have hTwo : |2*n*bd*be| ≤ 2*(B*D*E) := by
    calc
      |2*n*bd*be| = 2*|n*bd*be| := by rw [show 2*n*bd*be=2*(n*bd*be) by ring,abs_mul];norm_num
      _ ≤ 2*(B*D*E) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
  have hNum : |2*n*bd*be-ad*m*be-ae*m*bd| ≤ 4*B*D*E := by
    have h := (abs_sub (2*n*bd*be-ad*m*be) (ae*m*bd)).trans
      (add_le_add (abs_sub (2*n*bd*be) (ad*m*be)) le_rfl)
    nlinarith
  have hmPos : 0 < m := hl.trans_le hmLower
  have hPow : l^3 ≤ m^3 := pow_le_pow_left₀ hl.le hmLower 3
  calc
    |(2*n*bd*be-ad*m*be-ae*m*bd)/m^3| = |2*n*bd*be-ad*m*be-ae*m*bd|/m^3 := by
      rw [abs_div,abs_pow,abs_of_pos hmPos]
    _ ≤ (4*B*D*E)/m^3 := div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ (4*B*D*E)/l^3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
    _ = (4*B/l^3)*D*E := by ring

/-- Assume [`l` is positive](hyp:hl); [`l` is at most `m`](hyp:hmLower); [`l` is at most `m+t*b`](hyp:hmt); [`|n|` is at most `B`](hyp:hn); [`|m|` is at most `B`](hyp:hm); [`|a|` is at most `D`](hyp:ha); [`|b|` is at most `D`](hyp:hb). Then [The affine-ratio first-order Taylor remainder has absolute value at most `4 * B / l ^ 3 * t ^ 2 * D ^ 2`](goal). -/
lemma ratio_taylor_homogeneous_bound (n m a b B D t l : ℝ) (hl : 0 < l)
    (hmLower : l ≤ m) (hmt : l ≤ m+t*b)
    (hn : |n| ≤ B) (hm : |m| ≤ B) (ha : |a| ≤ D) (hb : |b| ≤ D) :
    |(n+t*a)/(m+t*b)-n/m-t*((a*m-n*b)/m^2)| ≤ (4*B/l^3)*t^2*D^2 := by
  have hNum := first_ratio_numerator_bound n m a b B D hn hm ha hb
  have hRem := ratio_remainder_bound n m a b t l D (2*B*D) hl hmLower (by linarith) hb hNum
  exact hRem.trans_eq (by ring)
end Papers.GeneralFunctional.AteUniformBoundsComponents

namespace Papers.GeneralFunctional.AteUniformBoundsComponents
open AteApplicationComponents
set_option maxHeartbeats 8000000 in
/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd). Then [One full-measure reference set satisfies the lower arm-mass bound and all separate base and direction coefficient bounds](goal).

In notation: `have B := 1 + 8 * |u|; have D := 4 * rawDirectionNorm μX Measure.count Measure.count normG normK d; ∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, l ≤ p (z, false) + p (z, true) ∧ |p (z, true)| ≤ B ∧ |(if z.2 = true then 1 else -1) * (p ((z.1, false), false) + p ((z.1, false), true) + p ((z.1, true), false) + p ((z.1, true), true))| ≤ B ∧ |p (z, false) + p (z, true)| ≤ B ∧ |d.1 (z, true)| ≤ D ∧ |(if z.2 = true then 1 else -1) * (d.1 ((z.1, false), false) + d.1 ((z.1, false), true) + d.1 ((z.1, true), false) + d.1 ((z.1, true), true))| ≤ D ∧ |d.1 (z, false) + d.1 (z, true)| ≤ D`. -/
lemma binary_separate_coefficient_bounds {X : Type*} [MeasurableSpace X]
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
    let B := 1+8*|u|
    let D := 4*rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      l ≤ p (z,false)+p (z,true) ∧ |p (z,true)| ≤ B ∧
      |(if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))| ≤ B ∧
      |p (z,false)+p (z,true)| ≤ B ∧ |d.1 (z,true)| ≤ D ∧
      |(if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))| ≤ D ∧
      |d.1 (z,false)+d.1 (z,true)| ≤ D := by
  dsimp only
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hDir := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) d.1 N hN hNorm.1
  have hDirZ := (Measure.ae_ae_of_ae_prod hDir).mono fun _ hz => Measure.ae_count_iff.mp hz
  have hDirX := (Measure.ae_ae_of_ae_prod hDirZ).mono fun _ hx => Measure.ae_count_iff.mp hx
  have hAllDir := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hDirX
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAd.2.2.2
  filter_upwards [hSlices,hAllDir] with z hz hdz
  have hff := hz.1 (false,false)
  have hft := hz.1 (false,true)
  have htf := hz.1 (true,false)
  have htt := hz.1 (true,true)
  have hdf := hz.1 (z.2,false)
  have hdt := hz.1 (z.2,true)
  change l/2 ≤ p ((z.1,false),false) ∧ p ((z.1,false),false) ≤ 2*u at hff
  change l/2 ≤ p ((z.1,false),true) ∧ p ((z.1,false),true) ≤ 2*u at hft
  change l/2 ≤ p ((z.1,true),false) ∧ p ((z.1,true),false) ≤ 2*u at htf
  change l/2 ≤ p ((z.1,true),true) ∧ p ((z.1,true),true) ≤ 2*u at htt
  change l/2 ≤ p (z,false) ∧ p (z,false) ≤ 2*u at hdf
  change l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u at hdt
  have hS : |(if z.2 then (1 : ℝ) else -1)|=1 := by cases z.2 <;> norm_num
  have hTotal : 0 ≤ p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true) := by
    linarith [hff.1,hft.1,htf.1,htt.1]
  have hDTotal : |d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)| ≤ 4*N := by
    apply abs_le.mpr
    have h₁ := abs_le.mp (hdz false false)
    have h₂ := abs_le.mp (hdz false true)
    have h₃ := abs_le.mp (hdz true false)
    have h₄ := abs_le.mp (hdz true true)
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
  refine ⟨by linarith [hdf.1,hdt.1],?_,?_,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg (show 0 ≤ p (z,true) by linarith [hdt.1])]
    linarith [hdt.2,le_abs_self u,abs_nonneg u]
  · rw [abs_mul,hS,one_mul,abs_of_nonneg hTotal]
    linarith [hff.2,hft.2,htf.2,htt.2,le_abs_self u]
  · rw [abs_of_nonneg (show 0 ≤ p (z,false)+p (z,true) by linarith [hdf.1,hdt.1])]
    linarith [hdf.2,hdt.2,le_abs_self u,abs_nonneg u]
  · exact (hdz z.2 true).trans (by linarith)
  · rw [abs_mul,hS,one_mul]
    exact hDTotal
  · exact (abs_add_le _ _).trans ((add_le_add (hdz z.2 false) (hdz z.2 true)).trans (by linarith))
end Papers.GeneralFunctional.AteUniformBoundsComponents

namespace Papers.GeneralFunctional.AteUniformBoundsComponents
/-- Assume [finite Lp membership `MemLp f 2 μ`](hyp:hf). Then [For a square-integrable function, its selected L2 presentation agrees with it almost everywhere](goal).

The conclusion in notation is `↑↑(presentationL2 μ f) =ᵐ[μ] f`. -/
lemma presentationL2_ae_of_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : MemLp f 2 μ) :
    (presentationL2 μ f : X → ℝ) =ᵐ[μ] f := by
  rw [presentationL2,dif_pos hf]
  exact MemLp.coeFn_toLp _

/-- With [absolute continuity of `ν` with respect to `μ`](hyp:hAC); [square integrability of `f` under `μ`](hyp:hf); [for almost every `x` under `μ`, the bound `|f x| ≤ C`](hyp:hBound), [The bound `eLpNorm ↑↑(presentationL2 μ f) ⊤ ν ≤ ENNReal.ofReal C` holds](goal). -/
lemma presentation_top_bound {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (hAC : ν ≪ μ) (f : X → ℝ) (hf : MemLp f 2 μ)
    (C : ℝ) (hBound : ∀ᵐ x ∂μ, |f x| ≤ C) :
    eLpNorm (presentationL2 μ f : X → ℝ) ⊤ ν ≤ ENNReal.ofReal C := by
  have hAbs : ∀ᵐ x ∂ν, ‖(presentationL2 μ f : X → ℝ) x‖ ≤ C := by
    filter_upwards [(presentationL2_ae_of_memLp μ f hf).filter_mono hAC.ae_le,hBound.filter_mono hAC.ae_le] with x hx hb
    simpa only [hx,Real.norm_eq_abs] using hb
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound hAbs
end Papers.GeneralFunctional.AteUniformBoundsComponents

namespace Papers.GeneralFunctional.AteUniformBoundsComponents
open AteApplicationComponents
set_option maxHeartbeats 10000000 in
/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [absolute continuity of the indicated measures (`ν.AbsolutelyContinuous (μX.prod Measure.count)`)](hyp:hAC). Then [The sum of the two first nuisance derivative essential norms is bounded by the explicit direction-norm multiple](goal).

In notation: `have B := 1 + 8 * |u|; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; eLpNorm (l2First (μX.prod Measure.count) (rawGamma binaryGammaSlice) p q d) ⊤ ν + eLpNorm (l2First (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q d) ⊤ ν ≤ ENNReal.ofReal (16 * B / l ^ 2 * Nd)`. -/
lemma binary_first_derivative_bounds {X : Type*} [MeasurableSpace X]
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
    (ν : Measure (X × Bool)) (hAC : ν ≪ μX.prod (Measure.count : Measure Bool)) :
    let B := 1+8*|u|
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    eLpNorm (l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d) ⊤ ν+
      eLpNorm (l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d) ⊤ ν ≤
        ENNReal.ofReal ((16*B/l^2)*Nd) := by
  dsimp only
  let B := 1+8*|u|
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hB : 0 < B := by dsimp only [B];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  let FG := fun z : X × Bool => (d.1 (z,true)*(p (z,false)+p (z,true))-p (z,true)*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^2
  let FA := fun z : X × Bool => (((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))*(p (z,false)+p (z,true))-((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^2
  have hCd := binary_separate_coefficient_bounds μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hGBound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |FG z| ≤ (8*B/l^2)*Nd := by
    filter_upwards [hCd] with z hz
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hz
    have h := first_ratio_homogeneous_bound _ _ _ _ B (4*Nd) l hl hl0 hng hmB hag hbd
    change |FG z| ≤ _ at h
    exact h.trans_eq (by ring)
  have hABound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |FA z| ≤ (8*B/l^2)*Nd := by
    filter_upwards [hCd] with z hz
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hz
    have h := first_ratio_homogeneous_bound _ _ _ _ B (4*Nd) l hl hl0 hna hmB haa hbd
    change |FA z| ≤ _ at h
    exact h.trans_eq (by ring)
  have hGMem := AteRatioLinearityComponents.binary_rawGamma_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hGClass := AteRatioLinearityComponents.binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hGNorm := presentation_top_bound (μX.prod (Measure.count : Measure Bool)) ν hAC FG hGMem ((8*B/l^2)*Nd) hGBound
  have hAMem := AteAlphaRegularityComponents.binary_rawAlpha_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hAClass := AteAlphaRegularityComponents.binary_rawAlpha_first_class μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hANorm := presentation_top_bound (μX.prod (Measure.count : Measure Bool)) ν hAC FA hAMem ((8*B/l^2)*Nd) hABound
  change eLpNorm (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d : X × Bool → ℝ) ⊤ ν+
    eLpNorm (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d : X × Bool → ℝ) ⊤ ν ≤ _
  rw [hGClass,hAClass]
  have hSum := add_le_add hGNorm hANorm
  apply hSum.trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

set_option maxHeartbeats 10000000 in
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:he); [`ν` is absolutely continuous with respect to `μX.prod (Measure.count : Measure Bool)`](hyp:hAC). Then [The sum of the two nuisance mixed second-derivative essential suprema under `ν` is at most `ENNReal.ofReal (128 * (1 + 8 * |u|) / l ^ 3 * Nd * Ne)`, where `Nd` and `Ne` are the specified real raw-direction sizes](goal). -/
lemma binary_second_derivative_bounds {X : Type*} [MeasurableSpace X]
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
      (μX.prod (Measure.count : Measure Bool)) normG normK e)
    (ν : Measure (X × Bool)) (hAC : ν ≪ μX.prod (Measure.count : Measure Bool)) :
    let B := 1+8*|u|
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    eLpNorm (l2Second (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e) ⊤ ν+
      eLpNorm (l2Second (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e) ⊤ ν ≤
        ENNReal.ofReal ((128*B/l^3)*Nd*Ne) := by
  dsimp only
  let B := 1+8*|u|
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hB : 0 < B := by dsimp only [B];positivity
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  let FG := fun z : X × Bool => (2*p (z,true)*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-d.1 (z,true)*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-e.1 (z,true)*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3
  let FA := fun z : X × Bool => (2*((if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true)))*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-((if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-((if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true)))*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3
  have hCd := binary_separate_coefficient_bounds μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hCe := binary_separate_coefficient_bounds μX l u hl model P Q p q hAd normG normK hG hK e he
  have hGBound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |FG z| ≤ (64*B/l^3)*Nd*Ne := by
    filter_upwards [hCd,hCe] with z hz hez
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hz
    obtain ⟨_hl0,_hng,_hna,_hmB,haeg,haea,hbe⟩ := hez
    have h := mixed_ratio_homogeneous_bound _ _ _ _ _ _ B (4*Nd) (4*Ne) l hl hl0 hng hmB hag hbd haeg hbe
    change |FG z| ≤ _ at h
    exact h.trans_eq (by ring)
  have hABound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |FA z| ≤ (64*B/l^3)*Nd*Ne := by
    filter_upwards [hCd,hCe] with z hz hez
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hz
    obtain ⟨_hl0,_hng,_hna,_hmB,haeg,haea,hbe⟩ := hez
    have h := mixed_ratio_homogeneous_bound _ _ _ _ _ _ B (4*Nd) (4*Ne) l hl hl0 hna hmB haa hbd haea hbe
    change |FA z| ≤ _ at h
    exact h.trans_eq (by ring)
  have hGMem := AteGammaRegularityComponents.binary_rawGamma_second_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d hd e he
  have hGClass := AteGammaRegularityComponents.binary_rawGamma_second_class μX l u hl model P Q p q hAd normG normK hG hK d hd e he
  have hGNorm := presentation_top_bound (μX.prod (Measure.count : Measure Bool)) ν hAC FG hGMem ((64*B/l^3)*Nd*Ne) hGBound
  have hAMem := AteAlphaRegularityComponents.binary_rawAlpha_second_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d hd e he
  have hAClass := AteAlphaRegularityComponents.binary_rawAlpha_second_class μX l u hl model P Q p q hAd normG normK hG hK d hd e he
  have hANorm := presentation_top_bound (μX.prod (Measure.count : Measure Bool)) ν hAC FA hAMem ((64*B/l^3)*Nd*Ne) hABound
  change eLpNorm (nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e : X × Bool → ℝ) ⊤ ν+
    eLpNorm (nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d e : X × Bool → ℝ) ⊤ ν ≤ _
  rw [hGClass,hAClass]
  have hSum := add_le_add hGNorm hANorm
  apply hSum.trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Papers.GeneralFunctional.AteUniformBoundsComponents

namespace Papers.GeneralFunctional.AteUniformBoundsComponents
open AteApplicationComponents
set_option maxHeartbeats 4000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat Qhat phat qhat`)](hyp:hAnchor), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK). Then [At every regular binary-model base, the sums of the two first-derivative essential norms and the two mixed-derivative essential norms are bounded by 16(1+8|u|)/l² times direction size and 128(1+8|u|)/l³ times the product of direction sizes respectively](goal).

The conclusion in notation is `Assumptions.NuisanceDerivativesBounded μX Measure.count Measure.count (binarySliceClass l u) model Phat phat qhat normG normK r binaryGammaSlice binaryAlphaSlice (16 * (1 + 8 * |u|) / l ^ 2) (128 * (1 + 8 * |u|) / l ^ 3)`. -/
lemma binary_nuisance_derivatives_bounded {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat phat qhat)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ) :
    Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat phat qhat normG normK r binaryGammaSlice binaryAlphaSlice
      (16*(1+8*|u|)/l^2) (128*(1+8*|u|)/l^3) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) Phat phat hAnchor.2.1
  have hAC : (trainingMarginal Phat : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  intro P Q p q hBase
  constructor
  · intro d hd
    exact binary_first_derivative_bounds μX l u hl model P Q p q hBase.1 normG normK hG hK d hd.1 _ hAC
  · intro d e hd he _hRectangle
    exact binary_second_derivative_bounds μX l u hl model P Q p q hBase.1 normG normK hG hK d hd.1 e he.1 _ hAC
end Papers.GeneralFunctional.AteUniformBoundsComponents

namespace Papers.GeneralFunctional.AteUniformBoundsComponents
open AteApplicationComponents
set_option maxHeartbeats 12000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt), and [absolute continuity `(ν : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool)`](hyp:hAC). Then [The sum of the regression and auxiliary L2 Taylor remainder norms under ν is at most 128(1+8|u|)t²N²/l³, where N is the raw direction norm](goal).

The conclusion in notation is `have B := 1 + 8 * |u|; have N := rawDirectionNorm μX Measure.count Measure.count normG normK d; eLpNorm (fun z => rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawGamma binaryGammaSlice p q z - t * l2First (μX.prod Measure.count) (rawGamma binaryGammaSlice) p q d z) 2 ↑ν + eLpNorm (fun z => rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawAlpha binaryAlphaSlice p q z - t * l2First (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q d z) 2 ↑ν ≤ ENNReal.ofReal (128 * B / l ^ 3 * t ^ 2 * N ^ 2)`. -/
lemma binary_taylor_remainder_bounds {X : Type*} [MeasurableSpace X]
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
    (Pt : ProbabilityMeasure ((X × Bool) × Bool)) (Qt : ProbabilityMeasure (X × Bool)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (ν : ProbabilityMeasure (X × Bool)) (hAC : (ν : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool)) :
    let B := 1+8*|u|
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    eLpNorm (fun z => rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma binaryGammaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d z)
      2 (ν : Measure (X × Bool))+
    eLpNorm (fun z => rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawAlpha binaryAlphaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d z)
      2 (ν : Measure (X × Bool)) ≤ ENNReal.ofReal ((128*B/l^3)*t^2*N^2) := by
  dsimp only
  let B := 1+8*|u|
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hB : 0 < B := by dsimp only [B];positivity
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  let ng := fun z : X × Bool => p (z,true)
  let na := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
  let m := fun z : X × Bool => p (z,false)+p (z,true)
  let ag := fun z : X × Bool => d.1 (z,true)
  let aa := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
  let b := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
  let FG := fun z => (ag z*m z-ng z*b z)/(m z)^2
  let FA := fun z => (aa z*m z-na z*b z)/(m z)^2
  have hCd := binary_separate_coefficient_bounds μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hCt := binary_separate_coefficient_bounds μX l u hl model Pt Qt _ _ hAt normG normK hG hK d hd
  have hGMem := AteRatioLinearityComponents.binary_rawGamma_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hAMem := AteAlphaRegularityComponents.binary_rawAlpha_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hGClass := AteRatioLinearityComponents.binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hAClass := AteAlphaRegularityComponents.binary_rawAlpha_first_class μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hGAE : l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d =ᵐ[μX.prod (Measure.count : Measure Bool)] FG := by
    change (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d : X × Bool → ℝ) =ᵐ[_] FG
    rw [hGClass]
    exact presentationL2_ae_of_memLp _ _ hGMem
  have hAAE : l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d =ᵐ[μX.prod (Measure.count : Measure Bool)] FA := by
    change (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d : X × Bool → ℝ) =ᵐ[_] FA
    rw [hAClass]
    exact presentationL2_ae_of_memLp _ _ hAMem
  have hBaseG : rawGamma binaryGammaSlice p q=(fun z => ng z/m z) := by rfl
  have hBaseA : rawAlpha binaryAlphaSlice p q=(fun z => na z/m z) := by rfl
  have hDen : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ m z+t*b z := by
    filter_upwards [hCt] with z hz
    have hLow := hz.1
    have hEq : Definitions.affineDensity p d.1 t (z,false)+Definitions.affineDensity p d.1 t (z,true)=m z+t*b z := by
      dsimp only [Definitions.affineDensity,m,b]
      ring
    rwa [hEq] at hLow
  have hGBound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      |rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
        rawGamma binaryGammaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d z| ≤
          (64*B/l^3)*t^2*N^2 := by
    filter_upwards [hCd,hDen,hGAE] with z hz hmz hdz
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hz
    rw [congrFun (binary_rawGamma_curve p q d t) z,hBaseG,hdz]
    change |(ng z+t*ag z)/(m z+t*b z)-ng z/m z-t*(((ag z)*m z-ng z*b z)/(m z)^2)| ≤ _
    have h := ratio_taylor_homogeneous_bound _ _ _ _ B (4*N) t l hl hl0 hmz hng hmB hag hbd
    exact h.trans_eq (by ring)
  have hGNorm : eLpNorm (fun z => rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma binaryGammaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d z) 2 (ν : Measure (X × Bool)) ≤
        ENNReal.ofReal ((64*B/l^3)*t^2*N^2) := by
    have hAbs := (hGBound.filter_mono hAC.ae_le).mono fun z hz => (show ‖(rawGamma binaryGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma binaryGammaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d z)‖ ≤ _ by simpa only [Real.norm_eq_abs] using hz)
    simpa using (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAbs)
  have hABound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      |rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
        rawAlpha binaryAlphaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d z| ≤
          (64*B/l^3)*t^2*N^2 := by
    filter_upwards [hCd,hDen,hAAE] with z hz hmz hdz
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hz
    rw [congrFun (binary_rawAlpha_affine_curve p q d t) z,hBaseA,hdz]
    change |(na z+t*aa z)/(m z+t*b z)-na z/m z-t*(((aa z)*m z-na z*b z)/(m z)^2)| ≤ _
    have h := ratio_taylor_homogeneous_bound _ _ _ _ B (4*N) t l hl hl0 hmz hna hmB haa hbd
    exact h.trans_eq (by ring)
  have hANorm : eLpNorm (fun z => rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawAlpha binaryAlphaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d z) 2 (ν : Measure (X × Bool)) ≤
        ENNReal.ofReal ((64*B/l^3)*t^2*N^2) := by
    have hAbs := (hABound.filter_mono hAC.ae_le).mono fun z hz => (show ‖(rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawAlpha binaryAlphaSlice p q z-t*l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q d z)‖ ≤ _ by simpa only [Real.norm_eq_abs] using hz)
    simpa using (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAbs)
  have hSum := add_le_add hGNorm hANorm
  apply hSum.trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model Phat Qhat phat qhat`](hyp:hAnchor); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [The conclusion gives a bound on the sum of both L2 Taylor remainders by the quadratic coefficient times squared time and squared direction size under the fixed anchor marginal for `μX Measure.count Measure.count (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice (128 * (1 + 8 * |u|) / l ^ 3)`](goal). -/
lemma binary_nuisance_taylor_remainders {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat phat qhat)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r ct : ℝ) :
    Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice
      (128*(1+8*|u|)/l^3) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) Phat phat hAnchor.2.1
  have hAC : (trainingMarginal Phat : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  intro P Q p q hBase d a t hDomain
  obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
  exact binary_taylor_remainder_bounds μX l u hl model P Q p q hBase.1 normG normK hG hK d hDomain.1.1
    Pt Qt t hAt.1 (trainingMarginal Phat) hAC
end Papers.GeneralFunctional.AteUniformBoundsComponents
