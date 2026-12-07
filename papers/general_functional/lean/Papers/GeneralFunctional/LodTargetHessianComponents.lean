module
public import Papers.GeneralFunctional.LodTargetRegularityComponents
public import Papers.GeneralFunctional.AteTargetHessianComponents
public import Papers.GeneralFunctional.DsTargetHessianComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.LodTargetHessianComponents
open LodTargetRegularityComponents LodTargetSliceComponents

/-- For [the raw training density `p`](hyp:p), [the raw target density `q`](hyp:q), [the training-and-target raw direction pair `d` and the second raw direction pair `e`](hyp:d,e), [the covariate evaluation point `x`](hyp:x), define [the arm-and-outcome contrast of the four mixed weighted-log coefficients kd c/m + ke b/m − w b c/m², using the base joint cells m, the two joint direction cells b and c, and the summed target masses w, kd, and ke](goal).

Names the full raw log-odds mixed target integrand with the candidate target density and both physical target-direction cross terms. -/
noncomputable def lodTargetMixedIntegrand {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (d e : RawDirection (X × Bool) Bool) (x : X) : ℝ :=
  let m := fun i : Bool × Bool => p ((x,i.1),i.2)
  let b := fun i : Bool × Bool => d.1 ((x,i.1),i.2)
  let c := fun i : Bool × Bool => e.1 ((x,i.1),i.2)
  let w := q (x,false)+q (x,true)
  let kd := d.2 (x,false)+d.2 (x,true)
  let ke := e.2 (x,false)+e.2 (x,true)
  let V := fun i : Bool × Bool => kd*(c i/m i)+ke*(b i/m i)-w*b i*c i/(m i)^2
  (V (true,true)-V (true,false))-(V (false,true)-V (false,false))

/-- [The explicit mixed target integrand is symmetric in its two complete raw directions](goal). -/
lemma mixed_integrand_symm {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (d e : RawDirection (X × Bool) Bool) (x : X) :
    lodTargetMixedIntegrand p q d e x=lodTargetMixedIntegrand p q e d x := by
  unfold lodTargetMixedIntegrand
  ring

/-- Assume [the quantified bounds and implications `∀ i : Bool × Bool,0 < p ((x,i.1),i.2)`](hyp:hPos). Then [Identifies the actual nested scalar slice derivative with the explicit mixed integrand on positive literal joint cells](goal).

The conclusion in notation is `sliceTargetSecond LodTargetSliceComponents.lodTargetSlice p q d e x = LodTargetHessianComponents.lodTargetMixedIntegrand p q d e x`. -/
lemma target_slice_second_formula {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (d e : RawDirection (X × Bool) Bool) (x : X)
    (hPos : ∀ i : Bool × Bool,0 < p ((x,i.1),i.2)) :
    sliceTargetSecond lodTargetSlice p q d e x=lodTargetMixedIntegrand p q d e x := by
  change deriv (fun s => deriv (fun t => lodTargetSlice x
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).2) 0) 0 = _
  simp_rw [target_slice_two_parameter_curve]
  have hD := weighted_affine_odds_partials
    (fun i : Bool × Bool => p ((x,i.1),i.2)) (fun i => d.1 ((x,i.1),i.2)) (fun i => e.1 ((x,i.1),i.2))
    (q (x,false)+q (x,true)) (d.2 (x,false)+d.2 (x,true)) (e.2 (x,false)+e.2 (x,true))
    0 0 (by intro i;simpa only [zero_mul,add_zero] using hPos i)
  simpa only [zero_mul,add_zero,lodTargetMixedIntegrand] using hD.2.deriv

/-- Assume [positivity of `l`](hyp:hl); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap γ LodTargetSliceComponents.lodTargetSlice`)](hyp:hRep); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, χ PQ.1 PQ.2 = Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2`](hyp:hActual); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [admissibility of the base laws and raw density versions in the regularity neighborhood (`RegularBase μX Measure.count Measure.count (binarySliceClass l u) model phat qhat r P Q p q`)](hyp:hBase); [local admissibility and finite norms of the density direction (`LocalDirection μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r P Q p q d`)](hyp:hd); [local admissibility and finite norms of the density direction (`LocalDirection μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r P Q p q e`)](hyp:he); [admissibility of the two-direction regularity rectangle (`RegularRectangle μX Measure.count Measure.count (binarySliceClass l u) model phat qhat r P Q p q d e`)](hyp:hRect). Then [Proves absolute integrability and identifies the actual original nested statistical target derivative with its mixed slice integral on every genuine model rectangle](goal).

In notation: `Integrable (LodTargetHessianComponents.lodTargetMixedIntegrand p q d e) μX ∧ targetSecondRaw μX Measure.count Measure.count P Q χ d e = ∫ (x : X), LodTargetHessianComponents.lodTargetMixedIntegrand p q d e x ∂μX`. -/
lemma target_second_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ lodTargetSlice)
    (χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ)
    (hActual : ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2)
    (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × Bool) Bool)
    (hd : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q d e) :
    Integrable (lodTargetMixedIntegrand p q d e) μX ∧
      targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) P Q χ d e=
        ∫ x,lodTargetMixedIntegrand p q d e x ∂μX := by
  have hDom := slice_differentiation_under_integral μX l u hl model phat qhat normG normK hG hK r hNoShift
  have hCells := AteTargetRegularityComponents.binary_base_slice_bounds μX l u hl model P Q p q hBase.1
    (hNoShift (P,Q) hBase.1.1)
  have hEq : sliceTargetSecond lodTargetSlice p q d e =ᵐ[μX] lodTargetMixedIntegrand p q d e := by
    filter_upwards [hCells] with x hx
    exact target_slice_second_formula p q d e x (fun i => (half_pos hl).trans_le (hx.1 i).1)
  obtain ⟨a,b,ha,hb,_hPr,B₀,B₁,B₂,_hB₀,_hB₁,hB₂,hMeas,hBounds⟩ := hDom P Q p q hBase d e hd he hRect
  have h0a : |(0 : ℝ)| ≤ a := by simpa using ha.le
  have h0b : |(0 : ℝ)| ≤ b := by simpa using hb.le
  have hM0 : AEStronglyMeasurable (sliceTargetSecond lodTargetSlice p q d e) μX := (hMeas 0 0 h0a h0b).2.2
  have hBound0 : ∀ᵐ x ∂μX,‖sliceTargetSecond lodTargetSlice p q d e x‖ ≤ B₂ x := by
    filter_upwards [hBounds] with x hx
    have h := (hx 0 0 h0a h0b).2.2.2.2
    change |sliceTargetSecond lodTargetSlice p q d e x| ≤ B₂ x at h
    simpa only [Real.norm_eq_abs] using h
  have hI : Integrable (sliceTargetSecond lodTargetSlice p q d e) μX := hB₂.mono' hM0 hBound0
  have hSecond := Case1GapComponents.target_second_as_slice_integral μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r armContrastMap γ
    lodTargetSlice hRep hDom P Q p q d e hBase hd he hRect
  have hCong := DsTargetHessianComponents.target_second_congr_on_rectangle μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r χ
    (Definitions.CsTargetFunctional armContrastMap γ) hActual P Q p q d e hRect
  exact ⟨hI.congr hEq,hCong.trans (hSecond.trans (integral_congr_ae hEq))⟩

/-- Assume [`L` is positive](hyp:hL); [`B` is nonnegative](hyp:hB); [`D` is nonnegative](hyp:hD); [`E` is nonnegative](hyp:hE); [`L` is at most `m`](hyp:hm); [`|d|` is at most `D`](hyp:hd); [`|e|` is at most `E`](hyp:he); [`|w|` is at most `B`](hyp:hw); [`|kd|` is at most `2*D`](hyp:hkd); [`|ke|` is at most `2*E`](hyp:hke). Then [Bounds each mixed coefficient using one base-only constant and both separate direction factors](goal). -/
lemma scalar_mixed_bound (m d e w kd ke L B D E : ℝ)
    (hL : 0 < L) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hm : L ≤ m) (hd : |d| ≤ D) (he : |e| ≤ E) (hw : |w| ≤ B)
    (hkd : |kd| ≤ 2*D) (hke : |ke| ≤ 2*E) :
    |kd*(e/m)+ke*(d/m)-w*d*e/m^2| ≤ (4/L+B/L^2)*D*E := by
  have hDivE := LodLogPathComponents.abs_div_bound m e L E hL hm he
  have hDivD := LodLogPathComponents.abs_div_bound m d L D hL hm hd
  have h1 : |kd*(e/m)| ≤ (2/L)*D*E := by
    rw [abs_mul]
    exact (mul_le_mul hkd hDivE (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |ke*(d/m)| ≤ (2/L)*D*E := by
    rw [abs_mul]
    exact (mul_le_mul hke hDivD (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hProd := LodUniformNuisanceComponents.product_square_bound m d e L D E hL hm hD hd he
  have hProdPos : |d*e/m^2| ≤ D*E/L^2 := by simpa only [neg_mul,neg_div,abs_neg] using hProd
  have h3 : |w*d*e/m^2| ≤ (B/L^2)*D*E := by
    rw [show w*d*e/m^2=w*(d*e/m^2) by ring,abs_mul]
    exact (mul_le_mul hw hProdPos (abs_nonneg _) hB).trans_eq (by ring)
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by ring))

/-- Assume [positivity of `L`](hyp:hL); [nonnegativity of `B`](hyp:hB); [nonnegativity of `D`](hyp:hD); [nonnegativity of `E`](hyp:hE); [nonnegativity of `δ`](hyp:hδ); [the numerical bounds `L ≤ m`](hyp:hm); [the numerical bounds `L ≤ v`](hyp:hv); [the numerical bounds `|m| ≤ B`](hyp:hmB); [the numerical bounds `|v| ≤ B`](hyp:hvB); [the numerical bounds `|d| ≤ D`](hyp:hd); [the numerical bounds `|e| ≤ E`](hyp:he); [the numerical bounds `|w| ≤ B`](hyp:hw); [the numerical bounds `|kd| ≤ 2 * D`](hyp:hkd); [the numerical bounds `|ke| ≤ 2 * E`](hyp:hke); [the numerical bounds `|v - m| ≤ δ`](hyp:hDiff); [the numerical bounds `|w' - w| ≤ 2 * δ`](hyp:hWDiff). Then [Bounds the full mixed coefficient change using both positive endpoints,including changing target weights,with no small-time restriction](goal).

In notation: `|kd * (e / v) + ke * (d / v) - w' * d * e / v ^ 2 - (kd * (e / m) + ke * (d / m) - w * d * e / m ^ 2)| ≤ (6 / L ^ 2 + 2 * B ^ 2 / L ^ 4) * δ * D * E`. -/
lemma scalar_mixed_change_bound (m v w w' d e kd ke L B D E δ : ℝ)
    (hL : 0 < L) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hm : L ≤ m) (hv : L ≤ v) (hmB : |m| ≤ B) (hvB : |v| ≤ B)
    (hd : |d| ≤ D) (he : |e| ≤ E) (hw : |w| ≤ B)
    (hkd : |kd| ≤ 2*D) (hke : |ke| ≤ 2*E)
    (hDiff : |v-m| ≤ δ) (hWDiff : |w'-w| ≤ 2*δ) :
    |(kd*(e/v)+ke*(d/v)-w'*d*e/v^2)-(kd*(e/m)+ke*(d/m)-w*d*e/m^2)| ≤
      (6/L^2+2*B^2/L^4)*δ*D*E := by
  have hRec := AteFirstDerivativeChangeComponents.reciprocal_change_bound m v L δ hL hm hv hDiff
  have hSq := AteFirstDerivativeChangeComponents.reciprocal_square_change_bound m v L B δ hL hm hv hmB hvB hDiff
  have hCoef : |kd*e+ke*d| ≤ 4*D*E := by
    have h1 : |kd*e| ≤ (2*D)*E := by rw [abs_mul];exact mul_le_mul hkd he (abs_nonneg _) (by positivity)
    have h2 : |ke*d| ≤ (2*E)*D := by rw [abs_mul];exact mul_le_mul hke hd (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have h1 : |(kd*e+ke*d)*(1/v-1/m)| ≤ (4*D*E)*(δ/L^2) := by
    rw [abs_mul]
    exact mul_le_mul hCoef hRec (abs_nonneg _) (by positivity)
  have hProd := LodUniformNuisanceComponents.product_square_bound v d e L D E hL hv hD hd he
  have hProdPos : |d*e/v^2| ≤ D*E/L^2 := by simpa only [neg_mul,neg_div,abs_neg] using hProd
  have h2 : |(w'-w)*d*e/v^2| ≤ (2*δ)*(D*E/L^2) := by
    rw [show (w'-w)*d*e/v^2=(w'-w)*(d*e/v^2) by ring,abs_mul]
    exact mul_le_mul hWDiff hProdPos (abs_nonneg _) (by positivity)
  have hCoef3 : |w*d*e| ≤ B*D*E := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hw hd (abs_nonneg _) hB) he (abs_nonneg _) (by positivity)
  have h3 : |w*d*e*(1/v^2-1/m^2)| ≤ (B*D*E)*(2*B*δ/L^4) := by
    rw [abs_mul]
    exact mul_le_mul hCoef3 hSq (abs_nonneg _) (by positivity)
  have hEq : (kd*(e/v)+ke*(d/v)-w'*d*e/v^2)-(kd*(e/m)+ke*(d/m)-w*d*e/m^2)=
      (kd*e+ke*d)*(1/v-1/m)-(w'-w)*d*e/v^2-w*d*e*(1/v^2-1/m^2) := by ring
  rw [hEq]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans_eq (by ring))

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the identity `Q=trainingMarginal P`](hyp:hNoShift), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK e`)](hyp:he). Then [Separates source-only base cell caps from exact homogeneous joint and target direction caps on one outer full-measure set](goal).

The conclusion in notation is `have B := 1 + 8 * |u|; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; ∀ᵐ (x : X) ∂μX, (∀ (i : Bool × Bool), l / 2 ≤ p ((x, i.1), i.2) ∧ |p ((x, i.1), i.2)| ≤ B ∧ |d.1 ((x, i.1), i.2)| ≤ Nd ∧ |e.1 ((x, i.1), i.2)| ≤ Ne) ∧ |q (x, false) + q (x, true)| ≤ B ∧ |d.2 (x, false) + d.2 (x, true)| ≤ 2 * Nd ∧ |e.2 (x, false) + e.2 (x, true)| ≤ 2 * Ne`. -/
lemma separate_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d e : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    let B := 1+8*|u|
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX,(∀ i : Bool × Bool,l/2 ≤ p ((x,i.1),i.2) ∧ |p ((x,i.1),i.2)| ≤ B ∧
      |d.1 ((x,i.1),i.2)| ≤ Nd ∧ |e.1 ((x,i.1),i.2)| ≤ Ne) ∧
      |q (x,false)+q (x,true)| ≤ B ∧ |d.2 (x,false)+d.2 (x,true)| ≤ 2*Nd ∧
      |e.2 (x,false)+e.2 (x,true)| ≤ 2*Ne := by
  dsimp only
  let B := 1+8*|u|
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hBase := AteTargetRegularityComponents.binary_base_slice_bounds μX l u hl model P Q p q hAd hNoShift
  have hD := AteTargetRegularityComponents.finite_direction_cell_bounds μX normG normK hG hK d hd
  have hE := AteTargetRegularityComponents.finite_direction_cell_bounds μX normG normK hG hK e he
  filter_upwards [hBase,hD,hE] with x hx hdx hex
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hP : |p ((x,i.1),i.2)| ≤ B := by
      rw [abs_of_pos ((half_pos hl).trans_le (hx.1 i).1)]
      dsimp only [B]
      linarith [(hx.1 i).2,le_abs_self u,abs_nonneg u]
    exact ⟨(hx.1 i).1,hP,hdx.1 i,hex.1 i⟩
  · rw [abs_of_nonneg (show 0 ≤ q (x,false)+q (x,true) by linarith [(hx.2 false).1,(hx.2 true).1])]
    linarith [(hx.2 false).2,(hx.2 true).2]
  · exact (abs_add_le _ _).trans ((add_le_add (hdx.2 false) (hdx.2 true)).trans_eq (by ring))
  · exact (abs_add_le _ _).trans ((add_le_add (hex.2 false) (hex.2 true)).trans_eq (by ring))

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the identity `Q=trainingMarginal P`](hyp:hNoShift), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK e`)](hyp:he). Then [Bounds the complete mixed integrand by a source-only constant times both original raw direction norms](goal).

The conclusion in notation is `have B := 1 + 8 * |u|; have L := l / 2; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; ∀ᵐ (x : X) ∂μX, |LodTargetHessianComponents.lodTargetMixedIntegrand p q d e x| ≤ 4 * (4 / L + B / L ^ 2) * Nd * Ne`. -/
lemma mixed_integrand_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d e : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    let B := 1+8*|u|
    let L := l/2
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX,|lodTargetMixedIntegrand p q d e x| ≤ (4*(4/L+B/L^2))*Nd*Ne := by
  dsimp only
  let B := 1+8*|u|
  let L := l/2
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp only [B];positivity
  have hL : 0 < L := half_pos hl
  filter_upwards [separate_coefficients μX l u hl model P Q p q hAd hNoShift normG normK hG hK d e hd he] with x hx
  let V := fun i : Bool × Bool => (d.2 (x,false)+d.2 (x,true))*(e.1 ((x,i.1),i.2)/p ((x,i.1),i.2))+
    (e.2 (x,false)+e.2 (x,true))*(d.1 ((x,i.1),i.2)/p ((x,i.1),i.2))-
      (q (x,false)+q (x,true))*d.1 ((x,i.1),i.2)*e.1 ((x,i.1),i.2)/(p ((x,i.1),i.2))^2
  have hArm (i : Bool × Bool) : |V i| ≤ (4/L+B/L^2)*Nd*Ne :=
    scalar_mixed_bound _ _ _ _ _ _ L B Nd Ne hL hB hNd hNe (hx.1 i).1 (hx.1 i).2.2.1 (hx.1 i).2.2.2
      hx.2.1 hx.2.2.1 hx.2.2.2
  change |(V (true,true)-V (true,false))-(V (false,true)-V (false,false))| ≤ _
  exact (four_contrast_bound _ _ _ _ ((4/L+B/L^2)*Nd*Ne) (hArm (true,true)) (hArm (true,false))
    (hArm (false,true)) (hArm (false,false))).trans_eq (by ring)

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hNoShift); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK a`](hyp:ha); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`](hyp:he); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t)`](hyp:hAdT); [the equality `Qt = trainingMarginal Pt`](hyp:hNoShiftT), [Bounds the complete endpoint change for all admitted density pairs by absolute time and all three original raw direction factors](goal). -/
lemma mixed_integrand_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (a d e : RawDirection (X × Bool) Bool)
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK a)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e)
    (Pt : ProbabilityMeasure ((X × Bool) × Bool)) (Qt : ProbabilityMeasure (X × Bool)) (t : ℝ)
    (hAdT : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t))
    (hNoShiftT : Qt=trainingMarginal Pt) :
    let B := 1+8*|u|
    let L := l/2
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX,|lodTargetMixedIntegrand (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e x-
      lodTargetMixedIntegrand p q d e x| ≤ (4*(6/L^2+2*B^2/L^4))*|t| * N*Nd*Ne := by
  dsimp only
  let B := 1+8*|u|
  let L := l/2
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp only [B];positivity
  have hL : 0 < L := half_pos hl
  have hA := AteTargetRegularityComponents.finite_direction_cell_bounds μX normG normK hG hK a ha
  have h0 := separate_coefficients μX l u hl model P Q p q hAd hNoShift normG normK hG hK d e hd he
  have hT := separate_coefficients μX l u hl model Pt Qt pt qt hAdT hNoShiftT normG normK hG hK d e hd he
  filter_upwards [hA,h0,hT] with x haX h0X htX
  let δ := |t| * N
  let V := fun (pr : (X × Bool) × Bool → ℝ) (qr : X × Bool → ℝ) (i : Bool × Bool) =>
    (d.2 (x,false)+d.2 (x,true))*(e.1 ((x,i.1),i.2)/pr ((x,i.1),i.2))+
      (e.2 (x,false)+e.2 (x,true))*(d.1 ((x,i.1),i.2)/pr ((x,i.1),i.2))-
      (qr (x,false)+qr (x,true))*d.1 ((x,i.1),i.2)*e.1 ((x,i.1),i.2)/(pr ((x,i.1),i.2))^2
  have hCellDiff (i : Bool × Bool) : |pt ((x,i.1),i.2)-p ((x,i.1),i.2)| ≤ δ := by
    change |p ((x,i.1),i.2)+t*a.1 ((x,i.1),i.2)-p ((x,i.1),i.2)| ≤ δ
    rw [add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left (haX.1 i) (abs_nonneg t)
  have hMassDiff : |(qt (x,false)+qt (x,true))-(q (x,false)+q (x,true))| ≤ 2*δ := by
    have hEq : (qt (x,false)+qt (x,true))-(q (x,false)+q (x,true))=
        t*(a.2 (x,false)+a.2 (x,true)) := by dsimp only [qt,Definitions.affineDensity];ring
    rw [hEq,abs_mul]
    have hCap : |a.2 (x,false)+a.2 (x,true)| ≤ 2*N :=
      (abs_add_le _ _).trans ((add_le_add (haX.2 false) (haX.2 true)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hCap (abs_nonneg t)).trans_eq (by dsimp only [δ];ring)
  have hArm (i : Bool × Bool) : |V pt qt i-V p q i| ≤ (6/L^2+2*B^2/L^4)*δ*Nd*Ne :=
    scalar_mixed_change_bound _ _ _ _ _ _ _ _ L B Nd Ne δ hL hB hNd hNe (by dsimp only [δ];positivity)
      (h0X.1 i).1 (htX.1 i).1 (h0X.1 i).2.1 (htX.1 i).2.1 (h0X.1 i).2.2.1
      (h0X.1 i).2.2.2 h0X.2.1 h0X.2.2.1 h0X.2.2.2 (hCellDiff i) hMassDiff
  change |((V pt qt (true,true)-V pt qt (true,false))-(V pt qt (false,true)-V pt qt (false,false)))-
    ((V p q (true,true)-V p q (true,false))-(V p q (false,true)-V p q (false,false)))| ≤ _
  have hEq : ((V pt qt (true,true)-V pt qt (true,false))-(V pt qt (false,true)-V pt qt (false,false)))-
      ((V p q (true,true)-V p q (true,false))-(V p q (false,true)-V p q (false,false)))=
      ((V pt qt (true,true)-V p q (true,true))-(V pt qt (true,false)-V p q (true,false)))-
      ((V pt qt (false,true)-V p q (false,true))-(V pt qt (false,false)-V p q (false,false))) := by ring
  rw [hEq]
  exact (four_contrast_bound _ _ _ _ ((6/L^2+2*B^2/L^4)*δ*Nd*Ne) (hArm (true,true)) (hArm (true,false))
    (hArm (false,true)) (hArm (false,false))).trans_eq (by dsimp only [δ];ring)

/-- Assume [`l` is positive](hyp:hl); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model armContrastMap γ lodTargetSlice`)](hyp:hRep); [for every `PQ ∈ model`, `χ PQ.1 PQ.2` equals `Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2`](hyp:hActual); [for every `PQ ∈ model`, `PQ.2` equals `trainingMarginal PQ.1`](hyp:hNoShift); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q`)](hyp:hBase); [the direction `d` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q d`)](hyp:hd); [the direction `e` has finite size and a positive feasible affine segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q e`)](hyp:he); [a positive two-sided parameter rectangle realizes admissible probability laws with literal affine densities staying within both specified anchor-distance caps (`RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q d e`)](hyp:hRect). Then [Bounds the actual nested statistical target Hessian after proving its absolutely integrable representation](goal). -/
lemma target_hessian_norm_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ lodTargetSlice)
    (χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ)
    (hActual : ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2)
    (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × Bool) Bool)
    (hd : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q d e) :
    let B := 1+8*|u|
    let L := l/2
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    |targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) P Q χ d e| ≤
      (4*(4/L+B/L^2))*Nd*Ne := by
  dsimp only
  have hI := target_second_integral μX l u hl model γ hRep χ hActual hNoShift phat qhat normG normK hG hK r
    P Q p q hBase d e hd he hRect
  have hBound := mixed_integrand_bound μX l u hl model P Q p q hBase.1 (hNoShift (P,Q) hBase.1.1)
    normG normK hG hK d e hd.1 he.1
  rw [hI.2]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX) (f := lodTargetMixedIntegrand p q d e)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm

/-- With [strict positivity of `l`](hyp:hl); [absolute integrability of the raw slice integrand and equality of its integral with the actual target at every admissible presentation for `μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap γ LodTargetSliceComponents.lodTargetSlice`](hyp:hRep); [for every `PQ ∈ model`, the equality `χ PQ.1 PQ.2 = Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2`](hyp:hActual); [for every `PQ ∈ model`, the equality `PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [admissibility and both anchor-density distances bounded by the neighborhood radius for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat r P Q p q`](hyp:hBase); [finite direction size and a positive feasible segment at the specified base for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r P Q p q d`](hyp:hd); [finite direction size and a positive feasible segment at the specified base for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r P Q p q e`](hyp:he); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat r P Q p q d e`](hyp:hRect); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK a`](hyp:ha); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat r Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e`](hyp:hRectT), [Bounds the actual target Hessian change using both genuine endpoint rectangles and recovered endpoint regular domains](goal). -/
lemma target_hessian_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ lodTargetSlice)
    (χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ)
    (hActual : ∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2)
    (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × Bool) Bool)
    (hd : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q d e)
    (a : RawDirection (X × Bool) Bool)
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK a)
    (Pt : ProbabilityMeasure ((X × Bool) × Bool)) (Qt : ProbabilityMeasure (X × Bool)) (t : ℝ)
    (hRectT : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r Pt Qt
      (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e) :
    let B := 1+8*|u|
    let L := l/2
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    |targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Pt Qt χ d e-
      targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) P Q χ d e| ≤
      (4*(6/L^2+2*B^2/L^4))*|t| * N*Nd*Ne := by
  dsimp only
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hDirsT := Case1GapComponents.regular_rectangle_local_directions μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model Pt Qt phat pt qhat qt normG normK d e r hd.1 he.1 hRectT
  obtain ⟨ρ,hρ,hSeg⟩ := hDirsT.1.2
  have hBaseT := Case1FeasibilityComponents.regular_base_of_segment μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model Pt Qt phat pt qhat qt d r ρ hρ.le hSeg
  have hI0 := target_second_integral μX l u hl model γ hRep χ hActual hNoShift phat qhat normG normK hG hK r
    P Q p q hBase d e hd he hRect
  have hIt := target_second_integral μX l u hl model γ hRep χ hActual hNoShift phat qhat normG normK hG hK r
    Pt Qt pt qt hBaseT d e hDirsT.1 hDirsT.2 hRectT
  have hBound := mixed_integrand_change_bound μX l u hl model P Q p q hBase.1 (hNoShift (P,Q) hBase.1.1)
    normG normK hG hK a d e ha hd.1 he.1 Pt Qt t hBaseT.1 (hNoShift (Pt,Qt) hBaseT.1.1)
  rw [hIt.2,hI0.2,← integral_sub hIt.1 hI0.1]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX)
    (f := fun x => lodTargetMixedIntegrand pt qt d e x-lodTargetMixedIntegrand p q d e x)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm

/-- With [strict positivity of `l`](hyp:hl); [absolute integrability of the raw slice integrand and equality of its integral with the actual target at every admissible presentation for `μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap γ LodTargetSliceComponents.lodTargetSlice`](hyp:hRep); [for every `PQ ∈ model`, the equality `PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [Chooses shared positive constants before all radii and windows and proves both complete original Hessian clauses for every target agreeing on the original model](goal). -/
lemma uniform_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ lodTargetSlice)
    (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) :
    ∃ Lχ₂ Lχ₃ : ℝ,0 < Lχ₂ ∧ 0 < Lχ₃ ∧ ∀ r ct : ℝ,
      ∀ χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ,
      (∀ PQ ∈ model,χ PQ.1 PQ.2=Definitions.CsTargetFunctional armContrastMap γ PQ.1 PQ.2) →
      Assumptions.TargetHessianBounds μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat normG normK χ r ct Lχ₂ Lχ₃ := by
  let B := 1+8*|u|
  let L := l/2
  let C2 := 4*(4/L+B/L^2)
  let C3 := 4*(6/L^2+2*B^2/L^4)
  have hPos2 : 0 < 1+C2 := by dsimp only [C2,L,B];positivity
  have hPos3 : 0 < 1+C3 := by dsimp only [C3,L,B];positivity
  refine ⟨1+C2,1+C3,hPos2,hPos3,?_⟩
  intro r ct χ hActual P Q p q hBase
  constructor
  · intro d e hd he hRect
    have hBound := target_hessian_norm_bound μX l u hl model γ hRep χ hActual hNoShift phat qhat
      normG normK hG hK r P Q p q hBase d e hd he hRect
    have hNd : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d := ENNReal.toReal_nonneg
    have hNe : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e := ENNReal.toReal_nonneg
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C2 ≤ 1+C2 by linarith) hNd) hNe)
  · intro a d e ρ t hDomain hd he hRect
    dsimp only
    intro hRectT
    let Pt := signedPathLaw P (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ a.1) t
    let Qt := signedPathLaw Q ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ a.2) t
    have hBound := target_hessian_change_bound μX l u hl model γ hRep χ hActual hNoShift phat qhat
      normG normK hG hK r P Q p q hBase d e hd he hRect a hDomain.1.1 Pt Qt t hRectT
    have hNa : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a := ENNReal.toReal_nonneg
    have hNd : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d := ENNReal.toReal_nonneg
    have hNe : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e := ENNReal.toReal_nonneg
    exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C3 ≤ 1+C3 by linarith) (abs_nonneg t)) hNa) hNd) hNe)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_lod_target_hessian_bounds in LodTargetHessianComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK). Then [Proves both complete original Hessian predicates for the actual LOD target and general integral target with the same constants on the unchanged full model](goal). -/
lemma concrete_lod_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u rModel : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat rModel l u)
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let χIntegral := Definitions.CsTargetFunctional armContrastMap γ
    let χActual := fun P (_Q : ProbabilityMeasure (X × Bool)) => Definitions.LodTarget μX P
    ∃ Lχ₂ Lχ₃ : ℝ,0 < Lχ₂ ∧ 0 < Lχ₃ ∧ ∀ r ct : ℝ,
      Assumptions.TargetHessianBounds μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual r ct Lχ₂ Lχ₃ ∧
      Assumptions.TargetHessianBounds μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χIntegral r ct Lχ₂ Lχ₃ := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat rModel l u)
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let χIntegral := Definitions.CsTargetFunctional armContrastMap γ
  let χActual := fun P (_Q : ProbabilityMeasure (X × Bool)) => Definitions.LodTarget μX P
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hRep := concrete_lod_target_slice_representation μX Phat phat hp l u rModel hl
  have hActual : ∀ PQ ∈ model,χActual PQ.1 PQ.2=χIntegral PQ.1 PQ.2 :=
    concrete_lod_target_agreement μX Phat phat hp l u rModel
  obtain ⟨Lχ₂,Lχ₃,h₂,h₃,hAll⟩ := uniform_target_hessian_bounds μX l u hl model γ hRep hNoShift
    (p Phat) (q (trainingMarginal Phat)) normG normK hG hK
  refine ⟨Lχ₂,Lχ₃,h₂,h₃,?_⟩
  intro r ct
  exact ⟨hAll r ct χActual hActual,hAll r ct χIntegral (fun _ _ => rfl)⟩

end Papers.GeneralFunctional.LodTargetHessianComponents
