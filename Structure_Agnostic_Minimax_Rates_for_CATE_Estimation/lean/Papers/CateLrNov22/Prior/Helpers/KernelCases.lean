module
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.Observation

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
/-- A [pair of scale functions](goal) consists of a sampling scale indexed by sample size
and a nuisance scale indexed by the two nuisance error radii. -/
abbrev Scales := (ℕ → ℝ) × (ℝ → ℝ → ℝ)
/-- For [a moment exponent](hyp:r), [an RKHS radius](hyp:R), and [a spectral
exponent](hyp:p), the [polynomial scale pair](goal) consists of the polynomial
sampling scale with both nuisance errors set to zero and the polynomial nuisance scale. -/
def polynomialScales (r : ℝ≥0∞) (R p : ℝ) : Scales :=
  (fun n => polynomialSampling r 0 0 R p n, fun eg em => polynomialNuisance r eg em R p)
/-- For [a moment exponent](hyp:r), [an RKHS radius](hyp:R), and [a covariate
dimension](hyp:d), the [Gaussian scale pair](goal) consists of the Gaussian sampling
scale with both nuisance errors set to zero and the Gaussian nuisance scale. -/
def gaussianScales (r : ℝ≥0∞) (R : ℝ) (d : ℕ) : Scales :=
  (fun n => gaussianSampling r 0 0 R n d, fun eg em => gaussianNuisance r eg em R d)
/-- For [a moment exponent](hyp:r) [at least two](hyp:hr), [an RKHS radius and
spectral exponent](hyp:R,p), [a positive radius](hyp:hR), [a covariate dimension](hyp:d),
and [a scale pair](hyp:sc) [equal to the polynomial pair with spectral exponent strictly
between zero and one, or to the Gaussian pair](hyp:hcase), the [nuisance scale](goal)
is the pair's nuisance function evaluated at [the two error radii](hyp:eg,em), which
are [nonnegative for the regression](hyp:hG) and [propensity](hyp:hM) errors. -/
def nuisanceScale (r : ℝ≥0∞) (hr : 2 ≤ r) (R p : ℝ) (hR : 0 < R) (d : ℕ)
    (sc : Scales)
    (hcase : (0 < p ∧ p < 1 ∧ sc = polynomialScales r R p) ∨ sc = gaussianScales r R d)
    (eg em : ℝ) (hG : 0 ≤ eg) (hM : 0 ≤ em) : ℝ :=
  sc.2 eg em
/-- For [a moment exponent](hyp:r), if [it is at least two](hyp:hr), [the RKHS radius is positive](hyp:hR),
[the scale pair is polynomial with spectral exponent strictly between zero and one,
or Gaussian](hyp:hcase), and [the regression](hyp:hG) and [propensity](hyp:hM)
error radii are nonnegative, then [the nuisance scale is nonnegative](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma nuisanceScale_nonneg (r : ℝ≥0∞) (hr : 2 ≤ r) (R p : ℝ) (hR : 0 < R) (d : ℕ)
    (sc : Scales)
    (hcase : (0 < p ∧ p < 1 ∧ sc = polynomialScales r R p) ∨ sc = gaussianScales r R d)
    (eg em : ℝ) (hG : 0 ≤ eg) (hM : 0 ≤ em) :
    0 ≤ nuisanceScale r hr R p hR d sc hcase eg em hG hM := by
  rcases hcase with ⟨hp, hp1, rfl⟩ | rfl
  · exact sourcePolynomialNuisance_nonneg r eg em hr hG hM R p hR hp hp1
  · exact sourceGaussianNuisance_nonneg r eg em hr hG hM R hR d
/-- For [a scale pair](hyp:sc) and [a canonical scale pair](hyp:canonical),
[scale agreement](goal) means [their sampling functions are equal](step:1) and
[their nuisance functions agree at every pair of nonnegative error radii](step:2). -/
def scaleAgreement (sc canonical : Scales) : Prop :=
  sc.1 = canonical.1 ∧ ∀ eg em : ℝ, 0 ≤ eg → 0 ≤ em → sc.2 eg em = canonical.2 eg em

/-- [Every scale pair agrees with itself on sampling sizes and nonnegative nuisance radii](goal). -/
lemma scaleAgreement_refl (sc : Scales) : scaleAgreement sc sc :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

-- keep: Symmetry is used by the source-domain assumption-invariance regression suite.
/-- If [one scale pair agrees with another](hyp:h), then [the second agrees with the first](goal). -/
lemma scaleAgreement_symm {sc sc' : Scales} (h : scaleAgreement sc sc') :
    scaleAgreement sc' sc :=
  ⟨h.1.symm, fun eg em hg hm => (h.2 eg em hg hm).symm⟩

-- keep: Transitivity is used by the source-domain assumption-invariance regression suite.
/-- If [a first scale pair agrees with a second](hyp:h) and [the second agrees
with a third](hyp:h'), then [the first agrees with the third](goal). -/
lemma scaleAgreement_trans {sc sc' sc'' : Scales}
    (h : scaleAgreement sc sc') (h' : scaleAgreement sc' sc'') :
    scaleAgreement sc sc'' :=
  ⟨h.1.trans h'.1, fun eg em hg hm => (h.2 eg em hg hm).trans (h'.2 eg em hg hm)⟩

/-- For [spectral data](hyp:data) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[a moment exponent](hyp:r), [an RKHS radius](hyp:R), [a spectral exponent](hyp:p),
[capacity and sup-norm constants](hyp:CLambda,CInfinity), [a Gaussian bandwidth](hyp:sigma),
and [a scale pair](hyp:sc), the [canonical upper-bound condition](goal) requires either
polynomial capacity and sup-norm interpolation with the exact polynomial scale pair,
or the Gaussian kernel condition with the exact Gaussian scale pair. -/
def canonicalUpperCase (data : (ℕ → ℝ) × (ℕ → H)) (r : ℝ≥0∞)
    (R p CLambda CInfinity sigma : ℝ) (sc : Scales) : Prop :=
  (capacityAt data.1 p CLambda ∧ assumption_l_infty (cubeMeasure d) H p CInfinity ∧
    sc = polynomialScales r R p) ∨
  (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ sc = gaussianScales r R d)
/-- For [spectral data](hyp:data) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[a moment exponent](hyp:r), [an RKHS radius](hyp:R), [a spectral exponent](hyp:p),
[lower and upper spectral constants](hyp:cLambda,CLambda), [a sup-norm interpolation
constant](hyp:CInfinity), [a Gaussian bandwidth](hyp:sigma), and [a scale pair](hyp:sc),
the [canonical minimax condition](goal) requires either the polynomial minimax
assumptions with the exact polynomial scale pair, or the Gaussian kernel condition
with the exact Gaussian scale pair. -/
def canonicalMinimaxCase (data : (ℕ → ℝ) × (ℕ → H)) (r : ℝ≥0∞)
    (R p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales) : Prop :=
  (assumption_lr_minimax_polynomial_case (cubeMeasure d) data r p cLambda CLambda CInfinity ∧
    sc = polynomialScales r R p) ∨
  (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ sc = gaussianScales r R d)
/-- For [spectral data](hyp:data) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[a moment exponent](hyp:r), [an RKHS radius](hyp:R), [a spectral exponent](hyp:p),
[capacity and sup-norm constants](hyp:CLambda,CInfinity), [a Gaussian bandwidth](hyp:sigma),
and [a scale pair](hyp:sc), the [upper-bound kernel assumption](goal) requires either
polynomial capacity and sup-norm interpolation with agreement with the polynomial
scales, or the Gaussian kernel condition with agreement with the Gaussian scales. -/
def assumption_pin_1 (data : (ℕ → ℝ) × (ℕ → H)) (r : ℝ≥0∞)
    (R p CLambda CInfinity sigma : ℝ) (sc : Scales) : Prop :=
  (capacityAt data.1 p CLambda ∧ assumption_l_infty (cubeMeasure d) H p CInfinity ∧
    scaleAgreement sc (polynomialScales r R p)) ∨
  (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ scaleAgreement sc (gaussianScales r R d))
/-- For [spectral data](hyp:data) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[a moment exponent](hyp:r), [an RKHS radius](hyp:R), [a spectral exponent](hyp:p),
[lower and upper spectral constants](hyp:cLambda,CLambda), [a sup-norm interpolation
constant](hyp:CInfinity), [a Gaussian bandwidth](hyp:sigma), and [a scale pair](hyp:sc),
the [minimax kernel assumption](goal) requires either the polynomial minimax
assumptions with agreement with the polynomial scales, or the Gaussian kernel
condition with agreement with the Gaussian scales. -/
def assumption_pin_2 (data : (ℕ → ℝ) × (ℕ → H)) (r : ℝ≥0∞)
    (R p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales) : Prop :=
  (assumption_lr_minimax_polynomial_case (cubeMeasure d) data r p cLambda CLambda CInfinity ∧
    scaleAgreement sc (polynomialScales r R p)) ∨
  (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧ scaleAgreement sc (gaussianScales r R d))
/-- For [spectral data](hyp:data) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[a moment exponent](hyp:r), [an RKHS radius](hyp:R), [a spectral exponent](hyp:p),
[lower and upper spectral constants](hyp:cLambda,CLambda), [a sup-norm interpolation
constant](hyp:CInfinity), [a Gaussian bandwidth](hyp:sigma), [a positive RKHS radius](hyp:hR),
and [a scale pair](hyp:sc) [satisfying the minimax kernel assumption](hyp:hcase),
the [sampling scale](goal) is the pair's sampling function evaluated at [the sample
size](hyp:n), [which is at least one](hyp:hn). -/
def samplingScale (data : (ℕ → ℝ) × (ℕ → H)) (r : ℝ≥0∞)
    (R p cLambda CLambda CInfinity sigma : ℝ) (hR : 0 < R) (sc : Scales)
    (hcase : assumption_pin_2 data r R p cLambda CLambda CInfinity sigma sc)
    (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  sc.1 n
/-- For [a moment exponent](hyp:r), if [the RKHS radius is positive](hyp:hR), [the scale pair satisfies the minimax
kernel assumption](hyp:hcase), and [the sample size is at least one](hyp:hn), then
[the selected sampling scale is strictly positive](goal). -/
lemma samplingScale_pos (data : (ℕ → ℝ) × (ℕ → H)) (r : ℝ≥0∞)
    (R p cLambda CLambda CInfinity sigma : ℝ) (hR : 0 < R) (sc : Scales)
    (hcase : assumption_pin_2 data r R p cLambda CLambda CInfinity sigma sc)
    (n : ℕ) (hn : 1 ≤ n) :
    0 < samplingScale data r R p cLambda CLambda CInfinity sigma hR sc hcase n hn := by
  change 0 < sc.1 n
  rcases hcase with ⟨hpoly, hs⟩ | ⟨hgauss, hs⟩ <;> rw [hs.1]
  · have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    change 0 < R^(p/(1+p)) * (n : ℝ)^(-(1/(2*(1+p))))
    exact mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hnR _)
  · exact positiveGaussianSampling_pos r 0 0 R hR n d hn
/-- For [a moment exponent](hyp:r), [an RKHS radius](hyp:R), [an overlap
constant](hyp:c), [a risk probability](hyp:gamma), [a kernel bound](hyp:kappa),
[a spectral exponent](hyp:p), [a Gaussian bandwidth](hyp:sigma), and [a sample
size](hyp:n) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d), the [lower-bound
scope](goal) requires [positive dimension](step:1), [moment exponent at least two](step:2),
[positive RKHS radius](step:3), [positive overlap constant](step:4) [below one quarter](step:5),
[positive risk probability](step:6) [below one half](step:7), [sample size at least one](step:8),
[the RKHS setup assumption](step:9), and [either the localized polynomial packet
setting and packet existence, or the Gaussian kernel condition](step:10). -/
def rkhsLowerScope (r : ℝ≥0∞) (R c gamma kappa p sigma : ℝ) (n : ℕ) : Prop :=
  1 ≤ d ∧ 2 ≤ r ∧ 0 < R ∧ 0 < c ∧ c < 1/4 ∧
  0 < gamma ∧ gamma < 1/2 ∧ 1 ≤ n ∧ assumption_rkhs_setup H kappa ∧
  ((assumption_localized_packet_setting p ∧ assumption_localized_packet (cubeMeasure d) H p) ∨
    assumption_lr_minimax_gaussian_case d sigma (H := H))
/-- For [an RKHS radius](hyp:R), [an overlap constant](hyp:c), [a risk
probability](hyp:gamma), [a kernel bound](hyp:kappa), [a spectral exponent](hyp:p),
[a Gaussian bandwidth](hyp:sigma), and [a sample size](hyp:n) in [an RKHS](hyp:H)
on a cube of [dimension](hyp:d), the [second-moment lower-bound assumption](goal)
is the lower-bound scope evaluated at moment exponent two. -/
def assumption_pin_4 (R c gamma kappa p sigma : ℝ) (n : ℕ) : Prop :=
  rkhsLowerScope (H := H) 2 R c gamma kappa p sigma n
/-- For [spectral data](hyp:data) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[an RKHS radius](hyp:R), [a spectral exponent](hyp:p), [lower and upper spectral
constants](hyp:cLambda,CLambda), [a sup-norm interpolation constant](hyp:CInfinity),
[a Gaussian bandwidth](hyp:sigma), and [a scale pair](hyp:sc), the [second-moment
minimax kernel assumption](goal) is the minimax kernel assumption at moment exponent two. -/
def assumption_pin_8 (data : (ℕ → ℝ) × (ℕ → H))
    (R p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales) : Prop :=
  assumption_pin_2 data 2 R p cLambda CLambda CInfinity sigma sc
/-- For [spectral data](hyp:data) in [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[a moment exponent](hyp:r), [an RKHS radius](hyp:R), [a spectral exponent](hyp:p),
[lower and upper spectral constants](hyp:cLambda,CLambda), [a sup-norm interpolation
constant](hyp:CInfinity), [a Gaussian bandwidth](hyp:sigma), and [a scale pair](hyp:sc),
the [sampling kernel assumption](goal) requires [moment exponent at least four](step:1)
and [either polynomial capacity, sup-norm interpolation, and tiled packets with the
polynomial sampling function, or the Gaussian condition with the Gaussian sampling
function](step:2); the lower spectral constant imposes no additional restriction here. -/
def assumption_pin_9 (data : (ℕ → ℝ) × (ℕ → H)) (r : ℝ≥0∞)
    (R p cLambda CLambda CInfinity sigma : ℝ) (sc : Scales) : Prop :=
  4 ≤ r ∧
    ((capacityAt data.1 p CLambda ∧ assumption_l_infty (cubeMeasure d) H p CInfinity ∧
      assumption_tiled_packet (cubeMeasure d) H p ∧
      sc.1 = (polynomialScales r R p).1) ∨
    (assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
      sc.1 = (gaussianScales r R d).1))
/-- Given [a choice of lower or upper assertion](hyp:lowerAssertion), [their moment
exponents](hyp:rLower,rUpper), [an RKHS radius](hyp:R), [a kernel bound](hyp:kappa),
[a spectral exponent](hyp:p), [capacity and sup-norm constants](hyp:CLambda,CInfinity),
[a Gaussian bandwidth](hyp:sigma), [an overlap constant](hyp:c), [a risk probability](hyp:gamma),
[the RKHS setup assumption](hyp:hk) for [an RKHS](hyp:H) on a cube of [dimension](hyp:d),
[ordered Mercer data](hyp:eigen), [a lower-bound sample size](hyp:nLower), [upper-bound
scales](hyp:upperScales), [a potential-outcome system](hyp:P), [its observation system](hyp:S),
[sample folds](hyp:fold), [nuisance estimates](hyp:input), [a clipping level](hyp:co),
[outcome bounds](hyp:Ymin,Ymax), [an outcome moment bound](hyp:MY), [nuisance error
radii](hyp:eg,em), [risk and nuisance failure probabilities](hyp:delta,deltaNuis), and
[a sample event](hyp:E), the [inherited scope assumption](goal) requires the selected
branch: the lower assertion has moment exponent from one up to four and the lower-bound
scope at its maximum with two; the upper assertion has moment exponent at least four,
positive radius and dimension, the RKHS setup, uniform cube design, the upper-bound
kernel assumption, and the observation conditions. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def assumption_pin_6 (lowerAssertion : Bool) (rLower rUpper : ℝ≥0∞)
    (R kappa p CLambda CInfinity sigma c gamma : ℝ) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (nLower : ℕ) (upperScales : Scales)
    (P : Causalean.PO.POSystem.{0,0,0}) (S : ObservationSystem (P := P) (X := Cube d))
    {nUpper L : ℕ} (fold : Fin L → Finset (Fin nUpper))
    (input : NuisanceInput (X := Cube d) fold)
    (co Ymin Ymax MY eg em delta deltaNuis : ℝ) (E : Set (Sample (Cube d) nUpper)) : Prop :=
  if lowerAssertion then
    (1 ≤ rLower ∧ rLower < 4 ∧
    rkhsLowerScope (H := H) (if rLower < 2 then 2 else rLower)
      R c gamma kappa p sigma nLower)
  else
    (4 ≤ rUpper ∧ 0 < R ∧ 1 ≤ d ∧ assumption_rkhs_setup H kappa ∧
    designLaw S = cubeMeasure d ∧
    assumption_pin_1 (mercer_system (cubeMeasure d) eigen)
      rUpper R p CLambda CInfinity sigma upperScales ∧
    upperObservationConditions S rUpper fold input co Ymin Ymax MY eg em delta deltaNuis E)

end
end Papers.CateLrNov22.Prior
