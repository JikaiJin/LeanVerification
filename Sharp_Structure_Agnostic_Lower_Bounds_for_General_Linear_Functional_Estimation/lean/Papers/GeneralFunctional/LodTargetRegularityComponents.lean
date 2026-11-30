module
public import Papers.GeneralFunctional.LodTargetSliceComponents
public import Papers.GeneralFunctional.LodUniformNuisanceComponents
public import Papers.GeneralFunctional.AteTargetRegularityComponents
public import Papers.GeneralFunctional.DsTargetRegularityComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.LodTargetRegularityComponents

/-- With [nonvanishing of `m + s * b + t * c`](hyp:hm), [Computes the genuine inner scalar derivative of an affine target weight times an affine logarithm](goal). -/
lemma weighted_affine_log_partial (m b c q kd ke s t : ℝ) (hm : m+s*b+t*c ≠ 0) :
    HasDerivAt (fun v => (q+s*kd+v*ke)*Real.log (m+s*b+v*c))
      (ke*Real.log (m+s*b+t*c)+(q+s*kd+t*ke)*(c/(m+s*b+t*c))) t := by
  have hu : HasDerivAt (fun v => m+s*b+v*c) c t := (hasDerivAt_mul_const c).const_add (m+s*b)
  have hq : HasDerivAt (fun v => q+s*kd+v*ke) ke t := (hasDerivAt_mul_const ke).const_add (q+s*kd)
  exact hq.mul (hu.log hm)

/-- Assume [nonvanishing or inequality `m+s*b+t*c ≠ 0`](hyp:hm). Then [Computes the actual nested mixed scalar derivative with both physical target-weight cross terms retained](goal).

The conclusion in notation is `HasDerivAt (fun u => deriv (fun v => (q + u * kd + v * ke) * Real.log (m + u * b + v * c)) t) (kd * (c / (m + s * b + t * c)) + ke * (b / (m + s * b + t * c)) - (q + s * kd + t * ke) * b * c / (m + s * b + t * c) ^ 2) s`. -/
lemma weighted_affine_log_mixed_partial (m b c q kd ke s t : ℝ) (hm : m+s*b+t*c ≠ 0) :
    HasDerivAt (fun u => deriv (fun v => (q+u*kd+v*ke)*Real.log (m+u*b+v*c)) t)
      (kd*(c/(m+s*b+t*c))+ke*(b/(m+s*b+t*c))-(q+s*kd+t*ke)*b*c/(m+s*b+t*c)^2) s := by
  have hu : HasDerivAt (fun u => m+u*b+t*c) b s := ((hasDerivAt_mul_const b).const_add m).add_const (t*c)
  have hq : HasDerivAt (fun u => q+u*kd+t*ke) kd s := ((hasDerivAt_mul_const kd).const_add q).add_const (t*ke)
  have hRatio := (hasDerivAt_const s c).div hu hm
  have hExplicit : HasDerivAt (fun u => ke*Real.log (m+u*b+t*c)+(q+u*kd+t*ke)*(c/(m+u*b+t*c)))
      (kd*(c/(m+s*b+t*c))+ke*(b/(m+s*b+t*c))-(q+s*kd+t*ke)*b*c/(m+s*b+t*c)^2) s := by
    apply (((hu.log hm).const_mul ke).add (hq.mul hRatio)).congr_deriv
    simp only [Pi.div_apply]
    ring
  apply hExplicit.congr_of_eventuallyEq
  have hne : ∀ᶠ u in 𝓝 s,m+u*b+t*c ≠ 0 := hu.continuousAt.eventually (eventually_ne_nhds hm)
  filter_upwards [hne] with u hmu
  exact (weighted_affine_log_partial m b c q kd ke u t hmu).deriv

/-- Assume [the pointwise identities or nonvanishing requirements `∀ (i : Bool × Bool), m i + s * b i + t * c i ≠ 0`](hyp:hm). Then [Combines four genuine weighted-log derivatives into the binary arm log-odds contrast derivatives](goal).

In notation: `have W := fun i u v => (q + u * kd + v * ke) * Real.log (m i + u * b i + v * c i); have D1 := fun i => ke * Real.log (m i + s * b i + t * c i) + (q + s * kd + t * ke) * (c i / (m i + s * b i + t * c i)); have D2 := fun i => kd * (c i / (m i + s * b i + t * c i)) + ke * (b i / (m i + s * b i + t * c i)) - (q + s * kd + t * ke) * b i * c i / (m i + s * b i + t * c i) ^ 2; HasDerivAt (fun v => W (true, true) s v - W (true, false) s v - (W (false, true) s v - W (false, false) s v)) (D1 (true, true) - D1 (true, false) - (D1 (false, true) - D1 (false, false))) t ∧ HasDerivAt (fun u => deriv (fun v => W (true, true) u v - W (true, false) u v - (W (false, true) u v - W (false, false) u v)) t) (D2 (true, true) - D2 (true, false) - (D2 (false, true) - D2 (false, false))) s`. -/
lemma weighted_four_log_partials (m b c : Bool × Bool → ℝ) (q kd ke s t : ℝ)
    (hm : ∀ i,m i+s*b i+t*c i ≠ 0) :
    let W := fun (i : Bool × Bool) (u v : ℝ) => (q+u*kd+v*ke)*Real.log (m i+u*b i+v*c i)
    let D1 := fun i : Bool × Bool => ke*Real.log (m i+s*b i+t*c i)+(q+s*kd+t*ke)*(c i/(m i+s*b i+t*c i))
    let D2 := fun i : Bool × Bool => kd*(c i/(m i+s*b i+t*c i))+ke*(b i/(m i+s*b i+t*c i))-
      (q+s*kd+t*ke)*b i*c i/(m i+s*b i+t*c i)^2
    HasDerivAt (fun v => (W (true,true) s v-W (true,false) s v)-(W (false,true) s v-W (false,false) s v))
      ((D1 (true,true)-D1 (true,false))-(D1 (false,true)-D1 (false,false))) t ∧
    HasDerivAt (fun u => deriv (fun v => (W (true,true) u v-W (true,false) u v)-(W (false,true) u v-W (false,false) u v)) t)
      ((D2 (true,true)-D2 (true,false))-(D2 (false,true)-D2 (false,false))) s := by
  dsimp only
  have h1 (i : Bool × Bool) := weighted_affine_log_partial (m i) (b i) (c i) q kd ke s t (hm i)
  constructor
  · exact ((h1 (true,true)).sub (h1 (true,false))).sub ((h1 (false,true)).sub (h1 (false,false)))
  · have hne (i : Bool × Bool) : ∀ᶠ u in 𝓝 s,m i+u*b i+t*c i ≠ 0 := by
      have h : HasDerivAt (fun u => m i+u*b i+t*c i) (b i) s :=
        ((hasDerivAt_mul_const (b i)).const_add (m i)).add_const (t*c i)
      exact h.continuousAt.eventually (eventually_ne_nhds (hm i))
    have h2 (i : Bool × Bool) := weighted_affine_log_mixed_partial (m i) (b i) (c i) q kd ke s t (hm i)
    apply (((h2 (true,true)).sub (h2 (true,false))).sub ((h2 (false,true)).sub (h2 (false,false)))).congr_of_eventuallyEq
    filter_upwards [hne (true,true),hne (true,false),hne (false,true),hne (false,false)] with u htt htf hft hff
    have hTT := weighted_affine_log_partial (m (true,true)) (b (true,true)) (c (true,true)) q kd ke u t htt
    have hTF := weighted_affine_log_partial (m (true,false)) (b (true,false)) (c (true,false)) q kd ke u t htf
    have hFT := weighted_affine_log_partial (m (false,true)) (b (false,true)) (c (false,true)) q kd ke u t hft
    have hFF := weighted_affine_log_partial (m (false,false)) (b (false,false)) (c (false,false)) q kd ke u t hff
    simp only [Pi.sub_apply]
    rw [hTT.deriv,hTF.deriv,hFT.deriv,hFF.deriv]
    exact ((hTT.sub hTF).sub (hFT.sub hFF)).deriv

/-- Assume [`l` is positive](hyp:hl); [`R` is nonnegative](hyp:hR); [`l` is at most `m`](hyp:hm); [`|m|` is at most `R`](hyp:hmR); [`|q|` is at most `R`](hyp:hq). Then [Bounds a weighted logarithm on a positive bounded cell interval](goal). -/
lemma weighted_log_value_bound (m q R l : ℝ) (hl : 0 < l) (hR : 0 ≤ R)
    (hm : l ≤ m) (hmR : |m| ≤ R) (hq : |q| ≤ R) :
    |q*Real.log m| ≤ R*(|Real.log l|+|Real.log R|) := by
  have hLog := LodRieszComponents.abs_log_bound l R m hl hm ((le_abs_self m).trans hmR)
  rw [abs_mul]
  exact mul_le_mul hq hLog (abs_nonneg _) hR

/-- Assume [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ R`](hyp:hR), and [the quantitative bound `l ≤ m`](hyp:hm), and [the quantitative bound `|m| ≤ R`](hyp:hmR), and [the quantitative bound `|c| ≤ R`](hyp:hc), and [the quantitative bound `|q| ≤ R`](hyp:hq), and [the quantitative bound `|ke| ≤ R`](hyp:hke). Then [Bounds its first derivative using the positive cell lower bound and finite weight and direction caps](goal).

The conclusion in notation is `|ke * Real.log m + q * (c / m)| ≤ R * (|Real.log l| + |Real.log R|) + R ^ 2 / l`. -/
lemma weighted_log_first_bound (m c q ke R l : ℝ) (hl : 0 < l) (hR : 0 ≤ R)
    (hm : l ≤ m) (hmR : |m| ≤ R) (hc : |c| ≤ R) (hq : |q| ≤ R) (hke : |ke| ≤ R) :
    |ke*Real.log m+q*(c/m)| ≤ R*(|Real.log l|+|Real.log R|)+R^2/l := by
  have h1 := weighted_log_value_bound m ke R l hl hR hm hmR hke
  have hDiv := LodLogPathComponents.abs_div_bound m c l R hl hm hc
  have h2 : |q*(c/m)| ≤ R^2/l := by
    rw [abs_mul]
    exact (mul_le_mul hq hDiv (abs_nonneg _) hR).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- With [strict positivity of `l`](hyp:hl); [nonnegativity of `R`](hyp:hR); [the bound `l ≤ m`](hyp:hm); [the bound `|b| ≤ R`](hyp:hb); [the bound `|c| ≤ R`](hyp:hc); [the bound `|q| ≤ R`](hyp:hq); [the bound `|kd| ≤ R`](hyp:hkd); [the bound `|ke| ≤ R`](hyp:hke), [Bounds the full mixed derivative including both target-weight cross terms](goal). -/
lemma weighted_log_mixed_bound (m b c q kd ke R l : ℝ) (hl : 0 < l) (hR : 0 ≤ R)
    (hm : l ≤ m) (hb : |b| ≤ R) (hc : |c| ≤ R) (hq : |q| ≤ R) (hkd : |kd| ≤ R) (hke : |ke| ≤ R) :
    |kd*(c/m)+ke*(b/m)-q*b*c/m^2| ≤ 2*R^2/l+R^3/l^2 := by
  have hCross (a k : ℝ) (ha : |a| ≤ R) (hk : |k| ≤ R) : |k*(a/m)| ≤ R^2/l := by
    rw [abs_mul]
    exact (mul_le_mul hk (LodLogPathComponents.abs_div_bound m a l R hl hm ha) (abs_nonneg _) hR).trans_eq (by ring)
  have hProd := LodUniformNuisanceComponents.product_square_bound m b c l R R hl hm hR hb hc
  have hPosProd : |b*c/m^2| ≤ R^2/l^2 := by simpa only [neg_mul,neg_div,abs_neg,pow_two] using hProd
  have hThird : |q*b*c/m^2| ≤ R^3/l^2 := by
    rw [show q*b*c/m^2=q*(b*c/m^2) by ring,abs_mul]
    exact (mul_le_mul hq hPosProd (abs_nonneg _) hR).trans_eq (by ring)
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (hCross c kd hc hkd) (hCross b ke hb hke)))
    hThird).trans_eq (by ring))

/-- Assume [the numerical bounds `|a| ≤ C`](hyp:ha); [the numerical bounds `|b| ≤ C`](hyp:hb); [the numerical bounds `|c| ≤ C`](hyp:hc); [the numerical bounds `|d| ≤ C`](hyp:hd). Then [Combines four absolute cell bounds into one bound for the complete arm contrast](goal).

In notation: `|a - b - (c - d)| ≤ 4 * C`. -/
lemma four_contrast_bound (a b c d C : ℝ) (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C) (hd : |d| ≤ C) :
    |(a-b)-(c-d)| ≤ 4*C := by
  exact (abs_sub _ _).trans ((add_le_add (abs_sub a b) (abs_sub c d)).trans
    ((add_le_add (add_le_add ha hb) (add_le_add hc hd)).trans_eq (by ring)))

/-- Assume [positivity `0 < a`](hyp:ha), and [positivity `0 < b`](hyp:hb). Then [Identifies the original log-odds ratio with a log-density difference when both literal cells are positive](goal).

The conclusion in notation is `logOdds (b / (a + b)) = Real.log b - Real.log a`. -/
lemma logOdds_fraction_eq_logs (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    logOdds (b/(a+b))=Real.log b-Real.log a := by
  have hRatio : (b/(a+b))/(1-b/(a+b))=b/a := by
    field_simp [ha.ne',(add_pos ha hb).ne']
    ring
  unfold logOdds
  rw [hRatio,Real.log_div hb.ne' ha.ne']

/-- Assume [the quantified bounds and implications `∀ i,0 < m i`](hyp:hm). Then [Identifies the actual weighted log-odds contrast with its four weighted logarithms on positive cells](goal).

The conclusion in notation is `q * (logOdds (m (true, true) / (m (true, false) + m (true, true))) - logOdds (m (false, true) / (m (false, false) + m (false, true)))) = q * Real.log (m (true, true)) - q * Real.log (m (true, false)) - (q * Real.log (m (false, true)) - q * Real.log (m (false, false)))`. -/
lemma weighted_odds_value_to_logs (m : Bool × Bool → ℝ) (q : ℝ) (hm : ∀ i,0 < m i) :
    q*(logOdds (m (true,true)/(m (true,false)+m (true,true)))-
      logOdds (m (false,true)/(m (false,false)+m (false,true))))=
      (q*Real.log (m (true,true))-q*Real.log (m (true,false)))-
        (q*Real.log (m (false,true))-q*Real.log (m (false,false))) := by
  rw [logOdds_fraction_eq_logs _ _ (hm (true,false)) (hm (true,true)),
    logOdds_fraction_eq_logs _ _ (hm (false,false)) (hm (false,true))]
  ring

/-- Assume [for every `i`, `m i+s*b i+t*c i` is positive](hyp:hm). Then [Transfers genuine first and nested mixed derivatives to the original log-odds contrast through local positive-cell equality](goal). -/
lemma weighted_affine_odds_partials (m b c : Bool × Bool → ℝ) (q kd ke s t : ℝ)
    (hm : ∀ i,0 < m i+s*b i+t*c i) :
    let M := fun (i : Bool × Bool) (u v : ℝ) => m i+u*b i+v*c i
    let Q := fun u v : ℝ => q+u*kd+v*ke
    let F := fun u v : ℝ => Q u v*(logOdds (M (true,true) u v/(M (true,false) u v+M (true,true) u v))-
      logOdds (M (false,true) u v/(M (false,false) u v+M (false,true) u v)))
    let D1 := fun i : Bool × Bool => ke*Real.log (M i s t)+Q s t*(c i/M i s t)
    let D2 := fun i : Bool × Bool => kd*(c i/M i s t)+ke*(b i/M i s t)-Q s t*b i*c i/(M i s t)^2
    HasDerivAt (fun v => F s v) ((D1 (true,true)-D1 (true,false))-(D1 (false,true)-D1 (false,false))) t ∧
      HasDerivAt (fun u => deriv (fun v => F u v) t)
        ((D2 (true,true)-D2 (true,false))-(D2 (false,true)-D2 (false,false))) s := by
  dsimp only
  let M := fun (i : Bool × Bool) (u v : ℝ) => m i+u*b i+v*c i
  let Q := fun u v : ℝ => q+u*kd+v*ke
  let F := fun u v : ℝ => Q u v*(logOdds (M (true,true) u v/(M (true,false) u v+M (true,true) u v))-
    logOdds (M (false,true) u v/(M (false,false) u v+M (false,true) u v)))
  let W := fun (i : Bool × Bool) (u v : ℝ) => Q u v*Real.log (M i u v)
  let L := fun u v : ℝ => (W (true,true) u v-W (true,false) u v)-(W (false,true) u v-W (false,false) u v)
  let D1 := fun i : Bool × Bool => ke*Real.log (M i s t)+Q s t*(c i/M i s t)
  let D2 := fun i : Bool × Bool => kd*(c i/M i s t)+ke*(b i/M i s t)-Q s t*b i*c i/(M i s t)^2
  change HasDerivAt (fun v => F s v) ((D1 (true,true)-D1 (true,false))-(D1 (false,true)-D1 (false,false))) t ∧
    HasDerivAt (fun u => deriv (fun v => F u v) t) ((D2 (true,true)-D2 (true,false))-(D2 (false,true)-D2 (false,false))) s
  have hLog := weighted_four_log_partials m b c q kd ke s t (fun i => (hm i).ne')
  have hEqInner (u : ℝ) (hu : ∀ i,0 < M i u t) : (fun v => F u v) =ᶠ[𝓝 t] (fun v => L u v) := by
    have hPosV (i : Bool × Bool) : ∀ᶠ v in 𝓝 t,0 < M i u v := by
      have hD : HasDerivAt (fun v => M i u v) (c i) t :=
        (hasDerivAt_mul_const (c i)).const_add (m i+u*b i)
      exact hD.continuousAt.eventually (eventually_gt_nhds (hu i))
    filter_upwards [hPosV (true,true),hPosV (true,false),hPosV (false,true),hPosV (false,false)] with v htt htf hft hff
    have hAll : ∀ i,0 < M i u v := by
      intro i
      rcases i with ⟨i₁,i₂⟩
      cases i₁ <;> cases i₂ <;> assumption
    exact weighted_odds_value_to_logs (fun i => M i u v) (Q u v) hAll
  constructor
  · exact hLog.1.congr_of_eventuallyEq (hEqInner s hm)
  · have hPosU (i : Bool × Bool) : ∀ᶠ u in 𝓝 s,0 < M i u t := by
      have hD : HasDerivAt (fun u => M i u t) (b i) s :=
        ((hasDerivAt_mul_const (b i)).const_add (m i)).add_const (t*c i)
      exact hD.continuousAt.eventually (eventually_gt_nhds (hm i))
    apply hLog.2.congr_of_eventuallyEq
    filter_upwards [hPosU (true,true),hPosU (true,false),hPosU (false,true),hPosU (false,false)] with u htt htf hft hff
    have hAll : ∀ i,0 < M i u t := by
      intro i
      rcases i with ⟨i₁,i₂⟩
      cases i₁ <;> cases i₂ <;> assumption
    exact (hEqInner u hAll).deriv_eq

/-- Assume [the quantified measurability requirements `∀ (i : Bool × Bool), Measurable (m i)`](hyp:hm); [the quantified measurability requirements `∀ (i : Bool × Bool), Measurable (b i)`](hyp:hb); [the quantified measurability requirements `∀ (i : Bool × Bool), Measurable (c i)`](hyp:hc); [measurability (`Measurable w`)](hyp:hw); [measurability (`Measurable kd`)](hyp:hkd); [measurability (`Measurable ke`)](hyp:hke); [positivity of `R`](hyp:hR); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, (∀ (i : Bool × Bool), l ≤ m i x ∧ |m i x| ≤ R ∧ |b i x| ≤ R ∧ |c i x| ≤ R) ∧ |w x| ≤ R ∧ |kd x| ≤ R ∧ |ke x| ≤ R`](hyp:hCoeff). Then [Supplies a common closed rectangle and integrable value and derivative envelopes for the actual log-odds function on one parameter-independent full-measure set](goal). -/
lemma weighted_odds_rectangle_data {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (m b c : Bool × Bool → X → ℝ) (w kd ke : X → ℝ)
    (hm : ∀ i,Measurable (m i)) (hb : ∀ i,Measurable (b i)) (hc : ∀ i,Measurable (c i))
    (hw : Measurable w) (hkd : Measurable kd) (hke : Measurable ke)
    (R l : ℝ) (hR : 0 < R) (hl : 0 < l)
    (hCoeff : ∀ᵐ x ∂μ,(∀ i,l ≤ m i x ∧ |m i x| ≤ R ∧ |b i x| ≤ R ∧ |c i x| ≤ R) ∧
      |w x| ≤ R ∧ |kd x| ≤ R ∧ |ke x| ≤ R) :
    let M := fun (i : Bool × Bool) (s t : ℝ) (x : X) => m i x+s*b i x+t*c i x
    let Q := fun (s t : ℝ) (x : X) => w x+s*kd x+t*ke x
    let F := fun (s t : ℝ) (x : X) => Q s t x*
      (logOdds (M (true,true) s t x/(M (true,false) s t x+M (true,true) s t x))-
        logOdds (M (false,true) s t x/(M (false,false) s t x+M (false,true) s t x)))
    ∃ δ : ℝ,0 < δ ∧ ∃ B₀ B₁ B₂ : X → ℝ,
      Integrable B₀ μ ∧ Integrable B₁ μ ∧ Integrable B₂ μ ∧
      (∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) μ ∧
        AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μ ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μ) ∧
      (∀ᵐ x ∂μ,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t)
          (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
        |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
        |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) := by
  dsimp only
  let M := fun (i : Bool × Bool) (s t : ℝ) (x : X) => m i x+s*b i x+t*c i x
  let Q := fun (s t : ℝ) (x : X) => w x+s*kd x+t*ke x
  let W := fun (i : Bool × Bool) (s t : ℝ) (x : X) => Q s t x*Real.log (M i s t x)
  let F := fun (s t : ℝ) (x : X) => Q s t x*
    (logOdds (M (true,true) s t x/(M (true,false) s t x+M (true,true) s t x))-
      logOdds (M (false,true) s t x/(M (false,false) s t x+M (false,true) s t x)))
  let D1 := fun (i : Bool × Bool) (s t : ℝ) (x : X) => ke x*Real.log (M i s t x)+Q s t x*(c i x/M i s t x)
  let D2 := fun (i : Bool × Bool) (s t : ℝ) (x : X) => kd x*(c i x/M i s t x)+ke x*(b i x/M i s t x)-
    Q s t x*b i x*c i x/(M i s t x)^2
  let δ := min 1 (l/(4*R))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let C0 := (3*R)*(|Real.log (l/4)|+|Real.log (3*R)|)
  let C1 := C0+(3*R)^2/(l/4)
  let C2 := 2*(3*R)^2/(l/4)+(3*R)^3/(l/4)^2
  have hR3 : R ≤ 3*R := by linarith
  have hMM (i : Bool × Bool) (s t : ℝ) : Measurable (M i s t) :=
    ((hm i).add ((hb i).const_mul s)).add ((hc i).const_mul t)
  have hQM (s t : ℝ) : Measurable (Q s t) := (hw.add (hkd.const_mul s)).add (hke.const_mul t)
  have hGM (a : Bool) (s t : ℝ) :
      Measurable (fun x => logOdds (M (a,true) s t x/(M (a,false) s t x+M (a,true) s t x))) := by
    have hg := (hMM (a,true) s t).div ((hMM (a,false) s t).add (hMM (a,true) s t))
    exact (hg.div (measurable_const.sub hg)).log
  have hFM (s t : ℝ) : Measurable (F s t) := (hQM s t).mul ((hGM true s t).sub (hGM false s t))
  have hD1M (i : Bool × Bool) (s t : ℝ) : Measurable (D1 i s t) :=
    (hke.mul (hMM i s t).log).add ((hQM s t).mul ((hc i).div (hMM i s t)))
  have hD2M (i : Bool × Bool) (s t : ℝ) : Measurable (D2 i s t) :=
    ((hkd.mul ((hc i).div (hMM i s t))).add (hke.mul ((hb i).div (hMM i s t)))).sub
      (((hQM s t).mul (hb i)).mul (hc i) |>.div ((hMM i s t).pow_const 2))
  have hPackets : ∀ᵐ x ∂μ,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
      HasDerivAt (fun v => F s v x) ((D1 (true,true) s t x-D1 (true,false) s t x)-
        (D1 (false,true) s t x-D1 (false,false) s t x)) t ∧
      HasDerivAt (fun u => deriv (fun v => F u v x) t) ((D2 (true,true) s t x-D2 (true,false) s t x)-
        (D2 (false,true) s t x-D2 (false,false) s t x)) s ∧
      |F s t x| ≤ 4*C0 ∧ |(D1 (true,true) s t x-D1 (true,false) s t x)-
        (D1 (false,true) s t x-D1 (false,false) s t x)| ≤ 4*C1 ∧
      |(D2 (true,true) s t x-D2 (true,false) s t x)-
        (D2 (false,true) s t x-D2 (false,false) s t x)| ≤ 4*C2 := by
    filter_upwards [hCoeff] with x hx
    intro s t hs ht
    have hMShift (i : Bool × Bool) : l/4 ≤ M i s t x ∧ |M i s t x| ≤ 3*R :=
      LodLogPathComponents.rectangle_cell_bounds _ _ _ l R s t hl hR (hx.1 i).1
        (hx.1 i).2.1 (hx.1 i).2.2.1 (hx.1 i).2.2.2 hs ht
    have hQShift : |Q s t x| ≤ 3*R := by
      calc
        _ ≤ |w x+s*kd x|+|t*ke x| := abs_add_le _ _
        _ ≤ |w x|+|s*kd x|+|t*ke x| := add_le_add (abs_add_le _ _) le_rfl
        _ = |w x|+|s| * |kd x|+|t| * |ke x| := by rw [abs_mul,abs_mul]
        _ ≤ R+1*R+1*R := add_le_add
          (add_le_add hx.2.1 (mul_le_mul (hs.trans (min_le_left _ _)) hx.2.2.1 (abs_nonneg _) zero_le_one))
          (mul_le_mul (ht.trans (min_le_left _ _)) hx.2.2.2 (abs_nonneg _) zero_le_one)
        _ = 3*R := by ring
    have hPos (i : Bool × Bool) : 0 < M i s t x := (by positivity : 0 < l/4).trans_le (hMShift i).1
    have hD : HasDerivAt (fun v => F s v x) ((D1 (true,true) s t x-D1 (true,false) s t x)-
        (D1 (false,true) s t x-D1 (false,false) s t x)) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t) ((D2 (true,true) s t x-D2 (true,false) s t x)-
          (D2 (false,true) s t x-D2 (false,false) s t x)) s :=
      weighted_affine_odds_partials (fun i => m i x) (fun i => b i x) (fun i => c i x) (w x) (kd x) (ke x) s t hPos
    have hArm0 (i : Bool × Bool) : |W i s t x| ≤ C0 :=
      weighted_log_value_bound _ _ (3*R) (l/4) (by positivity) (by positivity) (hMShift i).1 (hMShift i).2 hQShift
    have hArm1 (i : Bool × Bool) : |D1 i s t x| ≤ C1 :=
      weighted_log_first_bound _ _ _ _ (3*R) (l/4) (by positivity) (by positivity) (hMShift i).1
        (hMShift i).2 ((hx.1 i).2.2.2.trans hR3) hQShift (hx.2.2.2.trans hR3)
    have hArm2 (i : Bool × Bool) : |D2 i s t x| ≤ C2 :=
      weighted_log_mixed_bound _ _ _ _ _ _ (3*R) (l/4) (by positivity) (by positivity) (hMShift i).1
        ((hx.1 i).2.2.1.trans hR3) ((hx.1 i).2.2.2.trans hR3) hQShift
        (hx.2.2.1.trans hR3) (hx.2.2.2.trans hR3)
    refine ⟨hD.1,hD.2,?_,?_,?_⟩
    · have hEq : F s t x=(W (true,true) s t x-W (true,false) s t x)-
          (W (false,true) s t x-W (false,false) s t x) := weighted_odds_value_to_logs (fun i => M i s t x) (Q s t x) hPos
      rw [hEq]
      exact four_contrast_bound _ _ _ _ C0 (hArm0 (true,true)) (hArm0 (true,false)) (hArm0 (false,true)) (hArm0 (false,false))
    · exact four_contrast_bound _ _ _ _ C1 (hArm1 (true,true)) (hArm1 (true,false)) (hArm1 (false,true)) (hArm1 (false,false))
    · exact four_contrast_bound _ _ _ _ C2 (hArm2 (true,true)) (hArm2 (true,false)) (hArm2 (false,true)) (hArm2 (false,false))
  refine ⟨δ,hδ,(fun _ => 4*C0),(fun _ => 4*C1),(fun _ => 4*C2),
    integrable_const _,integrable_const _,integrable_const _,?_,?_⟩
  · intro s t hs ht
    have he1 : (fun x => (D1 (true,true) s t x-D1 (true,false) s t x)-
        (D1 (false,true) s t x-D1 (false,false) s t x)) =ᵐ[μ] (fun x => deriv (fun v => F s v x) t) :=
      hPackets.mono fun x hx => (hx s t hs ht).1.deriv.symm
    have he2 : (fun x => (D2 (true,true) s t x-D2 (true,false) s t x)-
        (D2 (false,true) s t x-D2 (false,false) s t x)) =ᵐ[μ]
        (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) :=
      hPackets.mono fun x hx => (hx s t hs ht).2.1.deriv.symm
    exact ⟨(hFM s t).aestronglyMeasurable,
      ((((hD1M (true,true) s t).sub (hD1M (true,false) s t)).sub
        ((hD1M (false,true) s t).sub (hD1M (false,false) s t))).aestronglyMeasurable.congr he1),
      ((((hD2M (true,true) s t).sub (hD2M (true,false) s t)).sub
        ((hD2M (false,true) s t).sub (hD2M (false,false) s t))).aestronglyMeasurable.congr he2)⟩
  · filter_upwards [hPackets] with x hx
    intro s t hs ht
    obtain ⟨h1,h2,h0,hb1,hb2⟩ := hx s t hs ht
    refine ⟨h1.differentiableAt.hasDerivAt,h2.differentiableAt.hasDerivAt,h0,?_,?_⟩
    · rwa [h1.deriv]
    · rwa [h2.deriv]

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hNoShift); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he). Then [Original admissibility and finite gauges give all joint-cell and physical target-weight coefficient bounds on one covariate full-measure set](goal).

In notation: `∃ R, 0 < R ∧ ∀ᵐ (x : X) ∂μX, (∀ (i : Bool × Bool), l / 2 ≤ p ((x, i.1), i.2) ∧ |p ((x, i.1), i.2)| ≤ R ∧ |d.1 ((x, i.1), i.2)| ≤ R ∧ |e.1 ((x, i.1), i.2)| ≤ R) ∧ |q (x, false) + q (x, true)| ≤ R ∧ |d.2 (x, false) + d.2 (x, true)| ≤ R ∧ |e.2 (x, false) + e.2 (x, true)| ≤ R`. -/
lemma target_coefficients {X : Type*} [MeasurableSpace X]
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
    ∃ R : ℝ,0 < R ∧ ∀ᵐ x ∂μX,
      (∀ i : Bool × Bool,l/2 ≤ p ((x,i.1),i.2) ∧ |p ((x,i.1),i.2)| ≤ R ∧
        |d.1 ((x,i.1),i.2)| ≤ R ∧ |e.1 ((x,i.1),i.2)| ≤ R) ∧
      |q (x,false)+q (x,true)| ≤ R ∧ |d.2 (x,false)+d.2 (x,true)| ≤ R ∧ |e.2 (x,false)+e.2 (x,true)| ≤ R := by
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  let R := 1+8*|u|+2*Nd+2*Ne
  have hR : 0 < R := by dsimp only [R];positivity
  have hBase := AteTargetRegularityComponents.binary_base_slice_bounds μX l u hl model P Q p q hAd hNoShift
  have hD := AteTargetRegularityComponents.finite_direction_cell_bounds μX normG normK hG hK d hd
  have hE := AteTargetRegularityComponents.finite_direction_cell_bounds μX normG normK hG hK e he
  refine ⟨R,hR,?_⟩
  filter_upwards [hBase,hD,hE] with x hx hdx hex
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hP : |p ((x,i.1),i.2)| ≤ 2*|u| := by
      rw [abs_of_pos ((half_pos hl).trans_le (hx.1 i).1)]
      linarith [(hx.1 i).2,le_abs_self u]
    exact ⟨(hx.1 i).1,hP.trans (by dsimp only [R];linarith [abs_nonneg u]),
      (hdx.1 i).trans (by dsimp only [R];linarith [abs_nonneg u]),
      (hex.1 i).trans (by dsimp only [R];linarith [abs_nonneg u])⟩
  · rw [abs_of_nonneg (show 0 ≤ q (x,false)+q (x,true) by linarith [(hx.2 false).1,(hx.2 true).1])]
    dsimp only [R]
    linarith [(hx.2 false).2,(hx.2 true).2]
  · exact (abs_add_le _ _).trans ((add_le_add (hdx.2 false) (hdx.2 true)).trans
      (by dsimp only [R];linarith [abs_nonneg u]))
  · exact (abs_add_le _ _).trans ((add_le_add (hex.2 false) (hex.2 true)).trans
      (by dsimp only [R];linarith [abs_nonneg u]))

/-- [Identifies the original raw target slice curve globally with its affine log-odds coefficients while retaining full physical target directions](goal). -/
lemma target_slice_two_parameter_curve {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (x : X) (s t : ℝ) :
    let M := fun i : Bool × Bool => p ((x,i.1),i.2)+s*d.1 ((x,i.1),i.2)+t*e.1 ((x,i.1),i.2)
    let Q := q (x,false)+q (x,true)+s*(d.2 (x,false)+d.2 (x,true))+t*(e.2 (x,false)+e.2 (x,true))
    LodTargetSliceComponents.lodTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2 =
      Q*(logOdds (M (true,true)/(M (true,false)+M (true,true)))-
        logOdds (M (false,true)/(M (false,false)+M (false,true)))) := by
  dsimp only [LodTargetSliceComponents.lodTargetSlice,Definitions.ConditionalDensitySlices,
    lodGammaSlice,binaryGammaSlice,Definitions.twoParameterDensity]
  congr 1
  ring

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [`Q` equals `trainingMarginal P`](hyp:hNoShift); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:he). Then [Derives measurable actual slice derivatives and common integrable envelopes on a positive closed local rectangle for every original candidate and finite direction pair](goal). -/
lemma slice_rectangle_data {X : Type*} [MeasurableSpace X]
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
    let F := fun s t x => LodTargetSliceComponents.lodTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
    ∃ δ : ℝ,0 < δ ∧ ∃ B₀ B₁ B₂ : X → ℝ,
      Integrable B₀ μX ∧ Integrable B₁ μX ∧ Integrable B₂ μX ∧
      (∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μX) ∧
      (∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t)
          (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
        |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
        |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) := by
  obtain ⟨R,hR,hCoeff⟩ := target_coefficients μX l u hl model P Q p q hAd hNoShift normG normK hG hK d e hd he
  have hp : Measurable p := hAd.2.1.1
  have hq : Measurable q := hAd.2.2.1.1
  have hpc (i : Bool × Bool) : Measurable (fun x : X => p ((x,i.1),i.2)) :=
    hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hdc (i : Bool × Bool) : Measurable (fun x : X => d.1 ((x,i.1),i.2)) :=
    hd.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hec (i : Bool × Bool) : Measurable (fun x : X => e.1 ((x,i.1),i.2)) :=
    he.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hqc (a : Bool) : Measurable (fun x : X => q (x,a)) := hq.comp (measurable_id.prodMk measurable_const)
  have hkdc (a : Bool) : Measurable (fun x : X => d.2 (x,a)) := hd.2.2.1.comp (measurable_id.prodMk measurable_const)
  have hkec (a : Bool) : Measurable (fun x : X => e.2 (x,a)) := he.2.2.1.comp (measurable_id.prodMk measurable_const)
  dsimp only
  simp_rw [target_slice_two_parameter_curve]
  exact weighted_odds_rectangle_data μX
    (fun i x => p ((x,i.1),i.2)) (fun i x => d.1 ((x,i.1),i.2)) (fun i x => e.1 ((x,i.1),i.2))
    (fun x => q (x,false)+q (x,true)) (fun x => d.2 (x,false)+d.2 (x,true)) (fun x => e.2 (x,false)+e.2 (x,true))
    hpc hdc hec ((hqc false).add (hqc true)) ((hkdc false).add (hkdc true)) ((hkec false).add (hkec true))
    R (l/2) hR (half_pos hl) hCoeff

/-- With [strict positivity of `l`](hyp:hl); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [for every `PQ ∈ model`, the equality `PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift), [Proves the complete original SliceDifferentiationUnderIntegral predicate on every original regular base and feasible rectangle](goal). -/
lemma slice_differentiation_under_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (r : ℝ) (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1) :
    Assumptions.SliceDifferentiationUnderIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r LodTargetSliceComponents.lodTargetSlice := by
  intro P Q p q hBase d e hd he hRect
  obtain ⟨δ,hδ,B₀,B₁,B₂,hB₀,hB₁,hB₂,hMeas,hAE⟩ := slice_rectangle_data μX l u hl model P Q p q hBase.1
    (hNoShift (P,Q) hBase.1.1) normG normK hG hK d e hd.1 he.1
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
  refine ⟨min a δ,min b δ,lt_min ha hδ,lt_min hb hδ,?_,B₀,B₁,B₂,hB₀,hB₁,hB₂,?_,?_⟩
  · intro s t hs ht
    exact hPresented s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · intro s t hs ht
    exact hMeas s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact hAE.mono fun x hx => fun s t hs ht => hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))

/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK). Then [Proves the complete original slice differentiation predicate and genuine statistical twice differentiability of both actual LOD and integral targets on the unchanged model](goal). -/
lemma concrete_lod_slice_and_target_C2 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u rModel rReg : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat rModel l u)
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let χIntegral := Definitions.CsTargetFunctional armContrastMap γ
    let χActual := fun P (_Q : ProbabilityMeasure (X × Bool)) => Definitions.LodTarget μX P
    Assumptions.SliceDifferentiationUnderIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg LodTargetSliceComponents.lodTargetSlice ∧
    Assumptions.TargetTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χIntegral rReg ∧
    Assumptions.TargetTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual rReg := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat rModel l u)
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let χIntegral := Definitions.CsTargetFunctional armContrastMap γ
  let χActual := fun P (_Q : ProbabilityMeasure (X × Bool)) => Definitions.LodTarget μX P
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hDom := slice_differentiation_under_integral μX l u hl model (p Phat) (q (trainingMarginal Phat)) normG normK hG hK rReg hNoShift
  have hRep := LodTargetSliceComponents.concrete_lod_target_slice_representation μX Phat phat hp l u rModel hl
  have hC2 := TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg
    armContrastMap γ LodTargetSliceComponents.lodTargetSlice hRep hDom
  have hEq : ∀ PQ ∈ model,χActual PQ.1 PQ.2=χIntegral PQ.1 PQ.2 :=
    LodTargetSliceComponents.concrete_lod_target_agreement μX Phat phat hp l u rModel
  exact ⟨hDom,hC2,DsTargetRegularityComponents.target_C2_congr_on_model μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg
    χActual χIntegral hEq hC2⟩

end Papers.GeneralFunctional.LodTargetRegularityComponents
