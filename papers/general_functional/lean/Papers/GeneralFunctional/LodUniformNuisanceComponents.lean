module
public import Papers.GeneralFunctional.LodGammaRegularityComponents
public import Papers.GeneralFunctional.AteFirstDerivativeChangeComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.LodUniformNuisanceComponents
open AteApplicationComponents LodGammaRegularityComponents

/-- Assume [positivity `0 < r`](hyp:hr). Then [Bounds the logarithm remainder for every positive scalar using its two concavity inequalities](goal).

The conclusion in notation is `|Real.log r - (r - 1)| ≤ (r - 1) ^ 2 / r`. -/
lemma log_unit_remainder (r : ℝ) (hr : 0 < r) :
    |Real.log r-(r-1)| ≤ (r-1)^2/r := by
  have hUp := Real.log_le_sub_one_of_pos hr
  have hLow := Real.one_sub_inv_le_log_of_pos hr
  rw [abs_of_nonpos (by linarith)]
  calc
    -(Real.log r-(r-1)) ≤ r-2+r⁻¹ := by linarith
    _ = (r-1)^2/r := by field_simp;ring

/-- Assume [positivity of `m`](hyp:hm); [positivity of `n`](hyp:hn). Then [Bounds the logarithm remainder between any two positive scalar endpoints without a local parameter restriction](goal).

In notation: `|Real.log n - Real.log m - (n - m) / m| ≤ (n - m) ^ 2 / (m * n)`. -/
lemma log_endpoint_remainder (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    |Real.log n-Real.log m-(n-m)/m| ≤ (n-m)^2/(m*n) := by
  have h := log_unit_remainder (n/m) (div_pos hn hm)
  have hEq : Real.log n-Real.log m-(n-m)/m=Real.log (n/m)-(n/m-1) := by
    rw [← Real.log_div hn.ne' hm.ne',sub_div,div_self hm.ne']
  have hRhs : (n/m-1)^2/(n/m)=(n-m)^2/(m*n) := by
    field_simp
  rw [hEq]
  exact h.trans_eq hRhs

/-- Assume [positivity `0 < l`](hyp:hl), and [the quantitative bound `l ≤ m`](hyp:hm), and [the quantitative bound `l ≤ m+t*b`](hyp:hmt). Then [Gives a quadratic logarithm remainder for any real affine-path parameter whose base and endpoint share a positive lower bound](goal).

The conclusion in notation is `|Real.log (m + t * b) - Real.log m - t * (b / m)| ≤ t ^ 2 * b ^ 2 / l ^ 2`. -/
lemma affine_log_endpoint_remainder (m b l t : ℝ) (hl : 0 < l)
    (hm : l ≤ m) (hmt : l ≤ m+t*b) :
    |Real.log (m+t*b)-Real.log m-t*(b/m)| ≤ t^2*b^2/l^2 := by
  have hmP := hl.trans_le hm
  have hmtP := hl.trans_le hmt
  have h := log_endpoint_remainder m (m+t*b) hmP hmtP
  have hDen : l^2 ≤ m*(m+t*b) := by
    simpa only [pow_two] using mul_le_mul hm hmt hl.le hmP.le
  have hNum : (m+t*b-m)^2=t^2*b^2 := by ring
  have hSub : (m+t*b-m)/m=t*(b/m) := by ring
  rw [hNum,hSub] at h
  exact h.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hl) hDen)

/-- Assume [`l` is positive](hyp:hl); [`l` is at most `m`](hyp:hm); [`l` is at most `m+t*b`](hyp:hmt). Then [Bounds reciprocal first-derivative changes using both positive endpoints for either sign of the time parameter](goal). -/
lemma reciprocal_derivative_change (m b e l t : ℝ) (hl : 0 < l)
    (hm : l ≤ m) (hmt : l ≤ m+t*b) :
    |e/(m+t*b)-e/m| ≤ |t| * |b| * |e|/l^2 := by
  have hmP := hl.trans_le hm
  have hmtP := hl.trans_le hmt
  have hEq : e/(m+t*b)-e/m=-(t*b*e)/(m*(m+t*b)) := by
    field_simp
    ring
  have hDen : l^2 ≤ m*(m+t*b) := by
    simpa only [pow_two] using mul_le_mul hm hmt hl.le hmP.le
  rw [hEq,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos (mul_pos hmP hmtP)]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hl) hDen

/-- Assume [`p` is measurable](hyp:hp); [`d.1` is measurable](hyp:hd); [`l` is positive](hyp:hl); [`C` is nonnegative](hyp:hC); [`D` is nonnegative](hyp:hD); [for almost every `z ∂μ`, for every `y`, `l` is at most `p (z,y)` and `|p (z,y)|` is at most `C`](hyp:hBase); [for almost every `z ∂μ`, for every `y`, `|d.1 (z,y)|` is at most `D`](hyp:hDir). Then [Identifies the actual original first L2 statistical representative almost everywhere while keeping base and direction bounds separate](goal). -/
lemma first_representation {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l C D : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ C)
    (hDir : ∀ᵐ z ∂μ,∀ y,|d.1 (z,y)| ≤ D) :
    MemLp (fun z => d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false)) 2 μ ∧
      l2First μ (rawGamma lodGammaSlice) p q d =ᵐ[μ]
        (fun z => d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false)) := by
  let R := 1+C+D
  have hR : 0 < R := by dsimp only [R];positivity
  have hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R := by
    filter_upwards [hBase,hDir] with z hz hdz
    intro y
    exact ⟨(hz y).1,(hz y).2.trans (by dsimp only [R];linarith),(hdz y).trans (by dsimp only [R];linarith)⟩
  have hMem := first_formula_memLp μ p d hp hd l R hl hBox
  have hClass := gamma_first_class μ p q d hp hd l R hl hR hBox
  refine ⟨hMem,?_⟩
  change (nuisanceFirst μ (rawGamma lodGammaSlice) p q d : X × Bool → ℝ) =ᵐ[μ] _
  rw [hClass]
  exact AteUniformBoundsComponents.presentationL2_ae_of_memLp μ _ hMem

/-- Assume [`p` is measurable](hyp:hp); [`d.1` is measurable](hyp:hd); [`e.1` is measurable](hyp:he); [`l` is positive](hyp:hl); [`C` is nonnegative](hyp:hC); [`D` is nonnegative](hyp:hD); [`E` is nonnegative](hyp:hE); [for almost every `z ∂μ`, for every `y`, `l` is at most `p (z,y)` and `|p (z,y)|` is at most `C`](hyp:hBase); [for almost every `z ∂μ`, for every `y`, `|d.1 (z,y)|` is at most `D`](hyp:hDir); [for almost every `z ∂μ`, for every `y`, `|e.1 (z,y)|` is at most `E`](hyp:hComp). Then [Identifies the actual original mixed L2 statistical representative almost everywhere while retaining both separate direction bounds](goal). -/
lemma second_representation {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1)
    (l C D E : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ C)
    (hDir : ∀ᵐ z ∂μ,∀ y,|d.1 (z,y)| ≤ D) (hComp : ∀ᵐ z ∂μ,∀ y,|e.1 (z,y)| ≤ E) :
    MemLp (fun z => -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2+
      d.1 (z,false)*e.1 (z,false)/(p (z,false))^2) 2 μ ∧
    l2Second μ (rawGamma lodGammaSlice) p q d e =ᵐ[μ]
      (fun z => -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2+d.1 (z,false)*e.1 (z,false)/(p (z,false))^2) := by
  let R := 1+C+D+E
  have hR : 0 < R := by dsimp only [R];positivity
  have hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R := by
    filter_upwards [hBase,hDir,hComp] with z hz hdz hez
    intro y
    exact ⟨(hz y).1,(hz y).2.trans (by dsimp only [R];linarith),
      (hdz y).trans (by dsimp only [R];linarith),(hez y).trans (by dsimp only [R];linarith)⟩
  have hMem := second_formula_memLp μ p d e hp hd he l R hl hR hBox
  have hClass := gamma_second_class μ p q d e hp hd he l R hl hR hBox
  refine ⟨hMem,?_⟩
  change (nuisanceSecond μ (rawGamma lodGammaSlice) p q d e : X × Bool → ℝ) =ᵐ[μ] _
  rw [hClass]
  exact AteUniformBoundsComponents.presentationL2_ae_of_memLp μ _ hMem

/-- Assume [absolute continuity `ν ≪ μ`](hyp:hAC), and [measurability of `p`](hyp:hp), and [measurability of `d.1`](hyp:hd), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ D`](hyp:hD), and [the almost-everywhere bounds `∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ C`](hyp:hBase), and [the almost-everywhere bounds `∀ᵐ z ∂μ,∀ y,|d.1 (z,y)| ≤ D`](hyp:hDir). Then [Bounds the original log-odds first derivative under any dominated measure with one exact homogeneous direction factor](goal).

The conclusion in notation is `eLpNorm (l2First μ (rawGamma lodGammaSlice) p q d) ⊤ ν ≤ ENNReal.ofReal (2 / l * D)`. -/
lemma first_bound {X : Type*} [MeasurableSpace X]
    (μ ν : Measure (X × Bool)) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l C D : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ C)
    (hDir : ∀ᵐ z ∂μ,∀ y,|d.1 (z,y)| ≤ D) :
    eLpNorm (l2First μ (rawGamma lodGammaSlice) p q d) ⊤ ν ≤ ENNReal.ofReal ((2/l)*D) := by
  have hRep := (first_representation μ p q d hp hd l C D hl hC hD hBase hDir).2
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hRep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,hDir.filter_mono hAC.ae_le] with z hz hb hdv
  rw [Real.norm_eq_abs,hz]
  have hT := LodLogPathComponents.abs_div_bound (p (z,true)) (d.1 (z,true)) l D hl (hb true).1 (hdv true)
  have hF := LodLogPathComponents.abs_div_bound (p (z,false)) (d.1 (z,false)) l D hl (hb false).1 (hdv false)
  exact (abs_sub _ _).trans ((add_le_add hT hF).trans_eq (by ring))

/-- With [strict positivity of `l`](hyp:hl); [the bound `l ≤ m`](hyp:hm); [nonnegativity of `D`](hyp:hD); [the bound `|b| ≤ D`](hyp:hb); [the bound `|c| ≤ E`](hyp:hc), [Bounds a mixed product coefficient with separate direction factors and a positive squared denominator lower bound](goal). -/
lemma product_square_bound (m b c l D E : ℝ) (hl : 0 < l) (hm : l ≤ m)
    (hD : 0 ≤ D) (hb : |b| ≤ D) (hc : |c| ≤ E) :
    |-b*c/m^2| ≤ D*E/l^2 := by
  have hmP := hl.trans_le hm
  have hE : 0 ≤ E := (abs_nonneg c).trans hc
  have hNum : |-b*c| ≤ D*E := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul hb hc (abs_nonneg _) hD
  rw [abs_div,abs_pow,abs_of_pos hmP]
  exact (div_le_div_of_nonneg_right hNum (sq_nonneg m)).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le hm 2))

/-- With [absolute continuity of `ν` with respect to `μ`](hyp:hAC); [measurability of `p`](hyp:hp); [measurability of `d.1`](hyp:hd); [measurability of `e.1`](hyp:he); [strict positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [nonnegativity of `E`](hyp:hE); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `l ≤ p (z, y)` and the bound `|p (z, y)| ≤ C`](hyp:hBase); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `|d.1 (z, y)| ≤ D`](hyp:hDir); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `|e.1 (z, y)| ≤ E`](hyp:hComp), [Bounds the original log-odds mixed derivative under any dominated measure with the product of both direction factors](goal). -/
lemma second_bound {X : Type*} [MeasurableSpace X]
    (μ ν : Measure (X × Bool)) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1)
    (l C D E : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ C)
    (hDir : ∀ᵐ z ∂μ,∀ y,|d.1 (z,y)| ≤ D) (hComp : ∀ᵐ z ∂μ,∀ y,|e.1 (z,y)| ≤ E) :
    eLpNorm (l2Second μ (rawGamma lodGammaSlice) p q d e) ⊤ ν ≤ ENNReal.ofReal ((2/l^2)*D*E) := by
  have hRep := (second_representation μ p q d e hp hd he l C D E hl hC hD hE hBase hDir hComp).2
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hRep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,
    hDir.filter_mono hAC.ae_le,hComp.filter_mono hAC.ae_le] with z hz hb hdv hev
  rw [Real.norm_eq_abs,hz]
  have hT := product_square_bound (p (z,true)) (d.1 (z,true)) (e.1 (z,true)) l D E hl (hb true).1 hD (hdv true) (hev true)
  have hF := product_square_bound (p (z,false)) (d.1 (z,false)) (e.1 (z,false)) l D E hl (hb false).1 hD (hdv false) (hev false)
  have hFF : |d.1 (z,false)*e.1 (z,false)/(p (z,false))^2| ≤ D*E/l^2 := by simpa only [neg_mul,neg_div,abs_neg] using hF
  exact (abs_add_le _ _).trans ((add_le_add hT hFF).trans_eq (by ring))

/-- Assume [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ D`](hyp:_hD), and [the quantitative bound `l ≤ m`](hyp:hm), and [the quantitative bound `l ≤ m+t*b`](hyp:hmt), and [the quantitative bound `|b| ≤ D`](hyp:hb). Then [Bounds the scalar logarithm Taylor remainder by the squared direction bound for all parameters with positive endpoints](goal).

The conclusion in notation is `|Real.log (m + t * b) - Real.log m - t * (b / m)| ≤ 1 / l ^ 2 * t ^ 2 * D ^ 2`. -/
lemma scalar_taylor_bound (m b l D t : ℝ) (hl : 0 < l) (_hD : 0 ≤ D)
    (hm : l ≤ m) (hmt : l ≤ m+t*b) (hb : |b| ≤ D) :
    |Real.log (m+t*b)-Real.log m-t*(b/m)| ≤ (1/l^2)*t^2*D^2 := by
  have hPow := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at hPow
  calc
    _ ≤ t^2*b^2/l^2 := affine_log_endpoint_remainder m b l t hl hm hmt
    _ ≤ t^2*D^2/l^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (sq_nonneg t)) (sq_nonneg l)
    _ = (1/l^2)*t^2*D^2 := by ring

/-- Assume [positivity of `l`](hyp:hl); [nonnegativity of `D`](hyp:hD); [the numerical bounds `l ≤ m`](hyp:hm); [the numerical bounds `l ≤ m + t * b`](hyp:hmt); [the numerical bounds `|b| ≤ D`](hyp:hb); [the numerical bounds `|e| ≤ E`](hyp:he). Then [Bounds scalar reciprocal derivative changes by absolute time and both direction factors at positive endpoints](goal).

In notation: `|e / (m + t * b) - e / m| ≤ 1 / l ^ 2 * |t| * D * E`. -/
lemma scalar_change_bound (m b e l D E t : ℝ) (hl : 0 < l) (hD : 0 ≤ D)
    (hm : l ≤ m) (hmt : l ≤ m+t*b) (hb : |b| ≤ D) (he : |e| ≤ E) :
    |e/(m+t*b)-e/m| ≤ (1/l^2)*|t| * D*E := by
  have hNum := mul_le_mul_of_nonneg_left (mul_le_mul hb he (abs_nonneg _) hD) (abs_nonneg t)
  calc
    _ ≤ |t| * |b| * |e|/l^2 := reciprocal_derivative_change m b e l t hl hm hmt
    _ ≤ (|t| * (D*E))/l^2 := div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hNum) (sq_nonneg l)
    _ = (1/l^2)*|t| * D*E := by ring

/-- Assume [absolute continuity of the indicated measures (`(↑ν).AbsolutelyContinuous μ`)](hyp:hAC); [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable d.1`)](hyp:hd); [positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μ, ∀ (y : Bool), l ≤ p (z, y) ∧ |p (z, y)| ≤ C`](hyp:hBase); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μ, ∀ (y : Bool), |d.1 (z, y)| ≤ D`](hyp:hDir); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μ, ∀ (y : Bool), l ≤ p (z, y) + t * d.1 (z, y)`](hyp:hStep). Then [Bounds the original log-odds L2 Taylor remainder under the fixed probability measure for every positive admitted endpoint](goal).

In notation: `eLpNorm (fun z => rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z - rawGamma lodGammaSlice p q z - t * l2First μ (rawGamma lodGammaSlice) p q d z) 2 ↑ν ≤ ENNReal.ofReal (2 / l ^ 2 * t ^ 2 * D ^ 2)`. -/
lemma taylor_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ] (ν : ProbabilityMeasure (X × Bool))
    (hAC : (ν : Measure (X × Bool)) ≪ μ)
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l C D t : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ C)
    (hDir : ∀ᵐ z ∂μ,∀ y,|d.1 (z,y)| ≤ D)
    (hStep : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y)+t*d.1 (z,y)) :
    eLpNorm (fun z => rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma lodGammaSlice p q z-t*l2First μ (rawGamma lodGammaSlice) p q d z) 2 (ν : Measure (X × Bool)) ≤
        ENNReal.ofReal ((2/l^2)*t^2*D^2) := by
  have hRep := (first_representation μ p q d hp hd l C D hl hC hD hBase hDir).2
  have hAbs : ∀ᵐ z ∂(ν : Measure (X × Bool)),‖rawGamma lodGammaSlice
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      rawGamma lodGammaSlice p q z-t*l2First μ (rawGamma lodGammaSlice) p q d z‖ ≤ (2/l^2)*t^2*D^2 := by
    filter_upwards [hRep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,
      hDir.filter_mono hAC.ae_le,hStep.filter_mono hAC.ae_le] with z hz hb hdv ht
    rw [Real.norm_eq_abs,hz]
    change |logOdds (binaryMean (Definitions.affineDensity p d.1 t) z)-logOdds (binaryMean p z)-
      t*(d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false))| ≤ _
    rw [LodRieszComponents.logOdds_mean_eq_logs p z (hl.trans_le (hb false).1) (hl.trans_le (hb true).1),
      LodRieszComponents.logOdds_mean_eq_logs (Definitions.affineDensity p d.1 t) z (hl.trans_le (ht false)) (hl.trans_le (ht true))]
    have hAlg : (Real.log (p (z,true)+t*d.1 (z,true))-Real.log (p (z,false)+t*d.1 (z,false)))-
        (Real.log (p (z,true))-Real.log (p (z,false)))-t*(d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false))=
        (Real.log (p (z,true)+t*d.1 (z,true))-Real.log (p (z,true))-t*(d.1 (z,true)/p (z,true)))-
        (Real.log (p (z,false)+t*d.1 (z,false))-Real.log (p (z,false))-t*(d.1 (z,false)/p (z,false))) := by ring
    change |(Real.log (p (z,true)+t*d.1 (z,true))-Real.log (p (z,false)+t*d.1 (z,false)))-
      (Real.log (p (z,true))-Real.log (p (z,false)))-t*(d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false))| ≤ _
    rw [hAlg]
    have hT := scalar_taylor_bound (p (z,true)) (d.1 (z,true)) l D t hl hD (hb true).1 (ht true) (hdv true)
    have hF := scalar_taylor_bound (p (z,false)) (d.1 (z,false)) l D t hl hD (hb false).1 (ht false) (hdv false)
    exact (abs_sub _ _).trans ((add_le_add hT hF).trans_eq (by ring))
  simpa using (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAbs)

/-- With [absolute continuity of `ν` with respect to `μ`](hyp:hAC); [measurability of `p`](hyp:hp); [measurability of `d.1`](hyp:hd); [measurability of `e.1`](hyp:he); [strict positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [nonnegativity of `E`](hyp:hE); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `l ≤ p (z, y)` and the bound `|p (z, y)| ≤ C`](hyp:hBase); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `|d.1 (z, y)| ≤ D`](hyp:hDir); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `|e.1 (z, y)| ≤ E`](hyp:hComp); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `l ≤ p (z, y) + t * d.1 (z, y)`](hyp:hStep), [Bounds the change of the actual original first statistical representative under any dominated measure for both time signs](goal). -/
lemma first_change_bound {X : Type*} [MeasurableSpace X]
    (μ ν : Measure (X × Bool)) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1)
    (l C D E t : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ C)
    (hDir : ∀ᵐ z ∂μ,∀ y,|d.1 (z,y)| ≤ D) (hComp : ∀ᵐ z ∂μ,∀ y,|e.1 (z,y)| ≤ E)
    (hStep : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y)+t*d.1 (z,y)) :
    eLpNorm (fun z => l2First μ (rawGamma lodGammaSlice) (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) e z-l2First μ (rawGamma lodGammaSlice) p q e z) ⊤ ν ≤
        ENNReal.ofReal ((2/l^2)*|t| * D*E) := by
  have hBaseStep : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y)+t*d.1 (z,y) ∧ |p (z,y)+t*d.1 (z,y)| ≤ C+|t| * D := by
    filter_upwards [hBase,hDir,hStep] with z hb hdv ht
    intro y
    refine ⟨ht y,?_⟩
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (hb y).2 (mul_le_mul_of_nonneg_left (hdv y) (abs_nonneg t)))
  have hRep := (first_representation μ p q e hp he l C E hl hC hE hBase hComp).2
  have hRepStep := (first_representation μ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e
    (hp.add (hd.const_mul t)) he l (C+|t| * D) E hl (by positivity) hE hBaseStep hComp).2
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hRep.filter_mono hAC.ae_le,hRepStep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,
    hDir.filter_mono hAC.ae_le,hComp.filter_mono hAC.ae_le,hStep.filter_mono hAC.ae_le] with z hz hzt hb hdv hev ht
  rw [Real.norm_eq_abs,hz,hzt]
  change |(e.1 (z,true)/(p (z,true)+t*d.1 (z,true))-e.1 (z,false)/(p (z,false)+t*d.1 (z,false)))-
    (e.1 (z,true)/p (z,true)-e.1 (z,false)/p (z,false))| ≤ _
  have hAlg : (e.1 (z,true)/(p (z,true)+t*d.1 (z,true))-e.1 (z,false)/(p (z,false)+t*d.1 (z,false)))-
      (e.1 (z,true)/p (z,true)-e.1 (z,false)/p (z,false))=
      (e.1 (z,true)/(p (z,true)+t*d.1 (z,true))-e.1 (z,true)/p (z,true))-
      (e.1 (z,false)/(p (z,false)+t*d.1 (z,false))-e.1 (z,false)/p (z,false)) := by ring
  rw [hAlg]
  have hT := scalar_change_bound (p (z,true)) (d.1 (z,true)) (e.1 (z,true)) l D E t hl hD (hb true).1 (ht true) (hdv true) (hev true)
  have hF := scalar_change_bound (p (z,false)) (d.1 (z,false)) (e.1 (z,false)) l D E t hl hD (hb false).1 (ht false) (hdv false) (hev false)
  exact (abs_sub _ _).trans ((add_le_add hT hF).trans_eq (by ring))

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd), [Almost everywhere under the covariate reference times binary counting measure, every outcome cell has density at least `l/2` and absolute density at most `2 * |u|`.](goal). -/
lemma base_cell_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),∀ y,l/2 ≤ p (z,y) ∧ |p (z,y)| ≤ 2*|u| := by
  filter_upwards [LodRieszComponents.candidate_cells μX l u model P Q p q hAd] with z hz
  intro y
  have h : l/2 ≤ p (z,y) ∧ p (z,y) ≤ 2*u := by
    cases y
    · exact hz.1
    · exact hz.2
  refine ⟨h.1,?_⟩
  rw [abs_of_pos ((half_pos hl).trans_le h.1)]
  linarith [h.2,le_abs_self u]

/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd). Then [Original finite direction gauges give exact homogeneous cell bounds including zero direction norms](goal).

In notation: `∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, ∀ (y : Bool), |d.1 (z, y)| ≤ rawDirectionNorm μX Measure.count Measure.count normG normK d`. -/
lemma direction_cell_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),∀ y,|d.1 (z,y)| ≤
      rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d := by
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNorm := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hRef := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) d.1 N hN hNorm.1
  exact (Measure.ae_ae_of_ae_prod hRef).mono fun z hz => Measure.ae_count_iff.mp hz

set_option maxHeartbeats 16000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat Qhat phat qhat`)](hyp:hAnchor), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK). Then [Proves all four complete original LOD nuisance predicates with positive shared constants above any requested floor before all radii and windows](goal).

The conclusion in notation is `∃ L₁ L₂, 0 < L₁ ∧ 0 < L₂ ∧ (floor ≤ L₁ ∧ floor ≤ L₂) ∧ ∀ (r ct : ℝ), Assumptions.NuisanceTwiceDifferentiable μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r lodGammaSlice binaryAlphaSlice ∧ Assumptions.NuisanceDerivativesBounded μX Measure.count Measure.count (binarySliceClass l u) model Phat phat qhat normG normK r lodGammaSlice binaryAlphaSlice L₁ L₂ ∧ Assumptions.NuisanceTaylorRemainders μX Measure.count Measure.count (binarySliceClass l u) model Phat phat qhat normG normK r ct lodGammaSlice binaryAlphaSlice L₂ ∧ Assumptions.FirstDerivativeChanges μX Measure.count Measure.count (binarySliceClass l u) model Phat phat qhat normG normK r ct lodGammaSlice binaryAlphaSlice L₁`. -/
lemma uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat phat qhat)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (floor : ℝ) :
    ∃ L₁ L₂ : ℝ,0 < L₁ ∧ 0 < L₂ ∧ (floor ≤ L₁ ∧ floor ≤ L₂) ∧ ∀ r ct : ℝ,
      Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat normG normK r lodGammaSlice binaryAlphaSlice ∧
      Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r lodGammaSlice binaryAlphaSlice L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct lodGammaSlice binaryAlphaSlice L₂ ∧
      Assumptions.FirstDerivativeChanges μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct lodGammaSlice binaryAlphaSlice L₁ := by
  let μ := μX.prod (Measure.count : Measure Bool)
  let c₁ := 2/(l/2)
  let c₂ := 2/(l/2)^2
  let A₁ := 16*(1+8*|u|)/l^2
  let A₂ := 128*(1+8*|u|)/l^3
  let Ac := 16*(2/l^2+2*(1+8*|u|)^2/l^4)
  let L₁ := 1+|floor|+c₁+A₁+c₂+Ac
  let L₂ := 1+|floor|+c₂+A₂
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁];positivity
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂];positivity
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁];positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂];positivity
  have hAc : 0 ≤ Ac := by dsimp only [Ac];positivity
  have hL₁ : 0 < L₁ := by dsimp only [L₁];positivity
  have hL₂ : 0 < L₂ := by dsimp only [L₂];positivity
  have hFirstLe : c₁+A₁ ≤ L₁ := by dsimp only [L₁];linarith [abs_nonneg floor]
  have hSecondLe : c₂+A₂ ≤ L₂ := by dsimp only [L₂];linarith [abs_nonneg floor]
  have hChangeG : c₂ ≤ L₁ := by dsimp only [L₁];linarith [abs_nonneg floor]
  have hChangeA : Ac ≤ L₁ := by dsimp only [L₁];linarith [abs_nonneg floor]
  have hFloor₁ : floor ≤ L₁ := by dsimp only [L₁];linarith [le_abs_self floor]
  have hFloor₂ : floor ≤ L₂ := by dsimp only [L₂];linarith [le_abs_self floor]
  have hMarg := GeneralUpperBiasComponents.marginal_represents μ (Measure.count : Measure Bool) Phat phat hAnchor.2.1
  have hAC : (trainingMarginal Phat : Measure (X × Bool)) ≪ μ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨L₁,L₂,hL₁,hL₂,⟨hFloor₁,hFloor₂⟩,?_⟩
  intro r ct
  have hOldBound := AteUniformBoundsComponents.binary_nuisance_derivatives_bounded μX l u hl model Phat Qhat phat qhat
    hAnchor normG normK hG hK r
  have hOldTaylor := AteUniformBoundsComponents.binary_nuisance_taylor_remainders μX l u hl model Phat Qhat phat qhat
    hAnchor normG normK hG hK r ct
  have hOldChange := AteFirstDerivativeChangeComponents.binary_first_derivative_changes μX l u hl model Phat Qhat phat qhat
    hAnchor normG normK hG hK r ct
  refine ⟨lod_nuisances_twice_differentiable μX l u hl model phat qhat normG normK hG hK r,?_,?_,?_⟩
  · intro P Q p q hBase
    constructor
    · intro d hd
      let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
      have hN : 0 ≤ N := ENNReal.toReal_nonneg
      have hΓ := first_bound μ (trainingMarginal Phat : Measure (X × Bool)) hAC p q d hBase.1.2.1.1 hd.1.1
        (l/2) (2*|u|) N (half_pos hl) (by positivity) hN (base_cell_bounds μX l u hl model P Q p q hBase.1)
        (direction_cell_bounds μX normG normK hG hK d hd.1)
      have hOld := (hOldBound P Q p q hBase).1 d hd
      have hα : eLpNorm (l2First μ (rawAlpha binaryAlphaSlice) p q d) ⊤ (trainingMarginal Phat : Measure _) ≤
          ENNReal.ofReal (A₁*N) := (le_add_of_nonneg_left (by positivity)).trans hOld
      calc
        _ ≤ ENNReal.ofReal (c₁*N)+ENNReal.ofReal (A₁*N) := add_le_add hΓ hα
        _ = ENNReal.ofReal ((c₁+A₁)*N) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring
        _ ≤ ENNReal.ofReal (L₁*N) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hFirstLe hN)
    · intro d e hd he hRect
      let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
      let E := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
      have hN : 0 ≤ N := ENNReal.toReal_nonneg
      have hE : 0 ≤ E := ENNReal.toReal_nonneg
      have hΓ := second_bound μ (trainingMarginal Phat : Measure (X × Bool)) hAC p q d e hBase.1.2.1.1 hd.1.1 he.1.1
        (l/2) (2*|u|) N E (half_pos hl) (by positivity) hN hE (base_cell_bounds μX l u hl model P Q p q hBase.1)
        (direction_cell_bounds μX normG normK hG hK d hd.1) (direction_cell_bounds μX normG normK hG hK e he.1)
      have hOld := (hOldBound P Q p q hBase).2 d e hd he hRect
      have hα : eLpNorm (l2Second μ (rawAlpha binaryAlphaSlice) p q d e) ⊤ (trainingMarginal Phat : Measure _) ≤
          ENNReal.ofReal (A₂*N*E) := (le_add_of_nonneg_left (by positivity)).trans hOld
      calc
        _ ≤ ENNReal.ofReal (c₂*N*E)+ENNReal.ofReal (A₂*N*E) := add_le_add hΓ hα
        _ = ENNReal.ofReal ((c₂+A₂)*N*E) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring
        _ ≤ ENNReal.ofReal (L₂*N*E) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecondLe hN) hE)
  · intro P Q p q hBase d a t hDomain
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    have hN : 0 ≤ N := ENNReal.toReal_nonneg
    obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
    have hAtCells := base_cell_bounds μX l u hl model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hAt.1
    have hStep : ∀ᵐ z ∂μ,∀ y,l/2 ≤ p (z,y)+t*d.1 (z,y) := hAtCells.mono fun z hz y => (hz y).1
    have hΓ := taylor_bound μ (trainingMarginal Phat) hAC p q d hBase.1.2.1.1 hDomain.1.1.1
      (l/2) (2*|u|) N t (half_pos hl) (by positivity) hN (base_cell_bounds μX l u hl model P Q p q hBase.1)
      (direction_cell_bounds μX normG normK hG hK d hDomain.1.1) hStep
    have hOld := hOldTaylor P Q p q hBase d a t hDomain
    have hα : eLpNorm (fun z => rawAlpha binaryAlphaSlice (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) z-rawAlpha binaryAlphaSlice p q z-
        t*l2First μ (rawAlpha binaryAlphaSlice) p q d z) 2 (trainingMarginal Phat : Measure _) ≤
        ENNReal.ofReal (A₂*t^2*N^2) := (le_add_of_nonneg_left (by positivity)).trans hOld
    calc
      _ ≤ ENNReal.ofReal (c₂*t^2*N^2)+ENNReal.ofReal (A₂*t^2*N^2) := add_le_add hΓ hα
      _ = ENNReal.ofReal ((c₂+A₂)*t^2*N^2) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring
      _ ≤ ENNReal.ofReal (L₂*t^2*N^2) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecondLe (sq_nonneg t)) (sq_nonneg N))
  · intro P Q p q hBase d e a t hDomain he heAt
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let E := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    have hN : 0 ≤ N := ENNReal.toReal_nonneg
    have hE : 0 ≤ E := ENNReal.toReal_nonneg
    obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
    have hAtCells := base_cell_bounds μX l u hl model Pt Qt
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hAt.1
    have hStep : ∀ᵐ z ∂μ,∀ y,l/2 ≤ p (z,y)+t*d.1 (z,y) := hAtCells.mono fun z hz y => (hz y).1
    have hΓ := first_change_bound μ (trainingMarginal Phat : Measure (X × Bool)) hAC p q d e
      hBase.1.2.1.1 hDomain.1.1.1 he.1.1 (l/2) (2*|u|) N E t (half_pos hl) (by positivity) hN hE
      (base_cell_bounds μX l u hl model P Q p q hBase.1)
      (direction_cell_bounds μX normG normK hG hK d hDomain.1.1)
      (direction_cell_bounds μX normG normK hG hK e he.1) hStep
    have hOld := hOldChange P Q p q hBase d e a t hDomain he heAt
    apply max_le
    · exact hΓ.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hChangeG (abs_nonneg t)) hN) hE))
    · exact (le_max_right _ _).trans (hOld.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hChangeA (abs_nonneg t)) hN) hE)))

/-- Assume [the raw density represents the anchor law and lies pointwise between a positive lower bound and its upper bound (`Assumptions.LodAnchorDensity μX Phat phat l u`)](hyp:hb); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK). Then [Derives all four complete original nuisance predicates on the unchanged concrete LOD model from the actual original anchor density atom](goal). -/
lemma concrete_lod_uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u rModel : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (floor : ℝ) :
    let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)
    let model := noShiftLocalModel (binaryLocalLaws μX phat rModel l u)
    ∃ L₁ L₂ : ℝ,0 < L₁ ∧ 0 < L₂ ∧ (floor ≤ L₁ ∧ floor ≤ L₂) ∧ ∀ r ct : ℝ,
      Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat normG normK r lodGammaSlice binaryAlphaSlice ∧
      Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r lodGammaSlice binaryAlphaSlice L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct lodGammaSlice binaryAlphaSlice L₂ ∧
      Assumptions.FirstDerivativeChanges μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct lodGammaSlice binaryAlphaSlice L₁ := by
  dsimp only
  let qhat := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) (trainingMarginal Phat)
  let model := noShiftLocalModel (binaryLocalLaws μX phat rModel l u)
  have hl := hb.2.1
  have hu : 0 < u := hl.trans_le hb.2.2.1
  have hLaw : Phat ∈ binaryLocalLaws μX phat rModel l u := by
    refine ⟨phat,hb.1,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : ((X × Bool) × Bool) → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact ae_of_all _ fun o => ⟨by linarith [(hb.2.2.2 o).1],by linarith [(hb.2.2.2 o).2]⟩
  have hMember : (Phat,trainingMarginal Phat) ∈ model := ⟨hLaw,rfl⟩
  have hAd := AteApplicationComponents.binary_candidate_admissible μX Phat phat hb.1 rModel l u Phat
    (trainingMarginal Phat) hMember
  have hSelf : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
  rw [hSelf] at hAd
  exact uniform_nuisance_regularity μX l u hl model Phat (trainingMarginal Phat) phat qhat hAd normG normK hG hK floor

end Papers.GeneralFunctional.LodUniformNuisanceComponents
