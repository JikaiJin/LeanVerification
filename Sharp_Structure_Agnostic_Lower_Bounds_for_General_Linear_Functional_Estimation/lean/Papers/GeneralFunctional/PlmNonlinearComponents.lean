module
public import Papers.GeneralFunctional.PlmLawComponents
public import Papers.GeneralFunctional.AteDirectionFeasibilityComponents
public import Papers.GeneralFunctional.UniformSymmetryComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PlmNonlinearComponents
open PlmLawComponents

/-- Assume [the real parameters `θ u v`](hyp:θ,u,v). Then [Names the source constant adjusted slope with the original denominator one minus u squared](goal). -/
noncomputable def adjustedSlope (θ u v : ℝ) : ℝ := (θ+u*v)/(1-u^2)

/-- For [the scalar propensity `g` and the scalar outcome mean `q` and the scalar slope `θ` and the first perturbation amplitude `u` and the second perturbation amplitude `v`](hyp:g,q,θ,u,v), [the treatment indicator `d` and the outcome indicator `y`](hyp:d,y), define [the four signed nonlinear perturbation coefficients, selected by the treatment and outcome indicators from the scalar propensity, outcome mean, slope, and two amplitudes](goal).

Names the four source perturbation coefficients with their original treatment and outcome signs.

Given by: `if d then if y then u*q-v*g+θ*u*(1-2*g) else u*(1-q)+v*g-θ*u*(1-2*g) else if y then -(u*q+v*(1-g)+θ*u*(1-2*g)) else u*(q-1)+v*(1-g)+θ*u*(1-2*g)`. -/
noncomputable def cellCoefficient (g q θ u v : ℝ) (d y : Bool) : ℝ :=
  if d then
    if y then u*q-v*g+θ*u*(1-2*g)
    else u*(1-q)+v*g-θ*u*(1-2*g)
  else
    if y then -(u*q+v*(1-g)+θ*u*(1-2*g))
    else u*(q-1)+v*(1-g)+θ*u*(1-2*g)

/-- For [the raw training density `p`](hyp:p), [the scalar slope `θ` and the first perturbation amplitude `u` and the second perturbation amplitude `v`](hyp:θ,u,v), [the covariate perturbation profile `Δ`](hyp:Δ), [the observation evaluation point `o`](hyp:o), define [the anchor joint cell density plus its nonlinear signed cell coefficient, at the adjusted scalar slope, times sqrt(g(1−g)) and the covariate profile, with g and the raw outcome mean taken from p](goal).

Defines the original nonlinear joint density perturbation using raw anchor means and the signed covariate profile. -/
noncomputable def nonlinearDensity {X : Type*} (p : (X × Bool) × Bool → ℝ)
    (θ u v : ℝ) (Δ : X → ℝ) (o : (X × Bool) × Bool) : ℝ :=
  let g := binaryPropensity p o.1.1
  let q := rawOutcomeMean p o.1.1
  p o+cellCoefficient g q (adjustedSlope θ u v) u v o.1.2 o.2*Real.sqrt (g*(1-g))*Δ o.1.1

/-- Assume [the quantitative bound `|u| ≤ 1/2`](hyp:hu). Then [The original half-unit amplitude cap keeps the slope denominator at least three quarters](goal).

The conclusion in notation is `3 / 4 ≤ 1 - u ^ 2`. -/
lemma slope_denominator (u : ℝ) (hu : |u| ≤ 1/2) : 3/4 ≤ 1-u^2 := by
  have h := abs_le.mp hu
  nlinarith [sq_nonneg u]

/-- Assume [the quantitative bound `|u| ≤ 1/2`](hyp:hu). Then [The adjusted slope satisfies the exact source constant-effect identity on every admitted amplitude](goal).

The conclusion in notation is `PlmNonlinearComponents.adjustedSlope θ u v * (1 - u ^ 2) = θ + u * v`. -/
lemma adjusted_slope_identity (θ u v : ℝ) (hu : |u| ≤ 1/2) :
    adjustedSlope θ u v*(1-u^2)=θ+u*v := by
  exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) (slope_denominator u hu)))

/-- Assume [the numerical bounds `|θ| ≤ 1`](hyp:hθ); [the numerical bounds `|u| ≤ 1 / 2`](hyp:hu); [the numerical bounds `|v| ≤ 1 / 2`](hyp:hv). Then [Bounds the adjusted slope uniformly from the original bounded anchor slope and both half-unit amplitudes](goal).

In notation: `|PlmNonlinearComponents.adjustedSlope θ u v| ≤ 2`. -/
lemma adjusted_slope_bound (θ u v : ℝ) (hθ : |θ| ≤ 1) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) :
    |adjustedSlope θ u v| ≤ 2 := by
  have hm := slope_denominator u hu
  have hmPos : 0 < 1-u^2 := by linarith
  have huv : |u*v| ≤ 1/4 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hu hv (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hNum : |θ+u*v| ≤ 5/4 := (abs_add_le _ _).trans (by linarith)
  rw [adjustedSlope,abs_div,abs_of_pos hmPos]
  exact (div_le_iff₀ hmPos).mpr (by linarith)

/-- With [nonnegativity of `g` and the bound `g ≤ 1`](hyp:hg), [Bounds the source square-root variance by one half and identifies its square on the full unit interval](goal). -/
lemma sqrt_variance (g : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) :
    0 ≤ Real.sqrt (g*(1-g)) ∧ Real.sqrt (g*(1-g)) ≤ 1/2 ∧ (Real.sqrt (g*(1-g)))^2=g*(1-g) := by
  have hNonneg : 0 ≤ g*(1-g) := mul_nonneg hg.1 (by linarith [hg.2])
  exact ⟨Real.sqrt_nonneg _,(Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1/2)).mpr (by nlinarith [sq_nonneg (g-1/2)]),Real.sq_sqrt hNonneg⟩

/-- With [the bound `|a| ≤ A`](hyp:ha); [the bound `|b| ≤ B`](hyp:hb); [the bound `|c| ≤ C`](hyp:hc), [Bounds a three-term scalar sum by the sum of separate absolute bounds](goal). -/
lemma abs_three_bound (a b c A B C : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a+b+c| ≤ A+B+C :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

/-- Assume [nonnegativity `0 ≤ g ∧ g ≤ 1`](hyp:hg), and [nonnegativity `0 ≤ q ∧ q ≤ 1`](hyp:hq), and [the quantitative bound `|θ| ≤ 2`](hyp:hθ). Then [Bounds all four source cell coefficients by three times the treatment amplitude plus the outcome amplitude](goal).

The conclusion in notation is `|PlmNonlinearComponents.cellCoefficient g q θ u v d y| ≤ 3 * |u| + |v|`. -/
lemma coefficient_bound (g q θ u v : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hθ : |θ| ≤ 2) (d y : Bool) : |cellCoefficient g q θ u v d y| ≤ 3*|u|+|v| := by
  have hUnit (a b : ℝ) (hb : |b| ≤ 1) : |a*b| ≤ |a| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg a)
  have hG : |g| ≤ 1 := by rw [abs_of_nonneg hg.1];exact hg.2
  have hG1 : |1-g| ≤ 1 := abs_le.mpr ⟨by linarith [hg.1,hg.2],by linarith [hg.1]⟩
  have hG2 : |1-2*g| ≤ 1 := abs_le.mpr ⟨by linarith [hg.2],by linarith [hg.1]⟩
  have hQ : |q| ≤ 1 := by rw [abs_of_nonneg hq.1];exact hq.2
  have hQ1 : |1-q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1,hq.2],by linarith [hq.1]⟩
  have hQm : |q-1| ≤ 1 := by simpa only [abs_sub_comm] using hQ1
  have hT : |θ*u*(1-2*g)| ≤ 2*|u| := by
    apply (hUnit (θ*u) _ hG2).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hθ (abs_nonneg u)
  cases d <;>cases y
  · exact (abs_three_bound _ _ _ _ _ _ (hUnit u _ hQm) (hUnit v _ hG1) hT).trans_eq (by ring)
  · rw [cellCoefficient,if_neg Bool.false_ne_true,if_pos rfl,abs_neg]
    exact (abs_three_bound _ _ _ _ _ _ (hUnit u _ hQ) (hUnit v _ hG1) hT).trans_eq (by ring)
  · change |u*(1-q)+v*g+-(θ*u*(1-2*g))| ≤ _
    exact (abs_three_bound _ _ _ _ _ _ (hUnit u _ hQ1) (hUnit v _ hG) (by simpa only [abs_neg] using hT)).trans_eq (by ring)
  · change |u*q+-(v*g)+θ*u*(1-2*g)| ≤ _
    exact (abs_three_bound _ _ _ _ _ _ (hUnit u _ hQ) (by simpa only [abs_neg] using hUnit v _ hG) hT).trans_eq (by ring)

/-- [The nonlinear density preserves the exact raw covariate mass without a pointwise normalization assumption](goal). -/
lemma covariate_mass_preserved {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (x : X) :
    binaryCovariateMass (nonlinearDensity p θ u v Δ) x=binaryCovariateMass p x := by
  simp only [binaryCovariateMass,binaryTreatmentMass,nonlinearDensity,cellCoefficient,Bool.false_eq_true,↓reduceIte]
  ring

/-- [Computes the exact treated-marginal perturbation of the source density](goal). -/
lemma treatment_mass_shift {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (x : X) :
    binaryTreatmentMass (nonlinearDensity p θ u v Δ) x true=binaryTreatmentMass p x true+u*Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x := by
  simp only [binaryTreatmentMass,nonlinearDensity,cellCoefficient,Bool.false_eq_true,↓reduceIte]
  ring

/-- [Computes the exact outcome-marginal perturbation of the source density](goal). -/
lemma outcome_mass_shift {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (x : X) :
    nonlinearDensity p θ u v Δ ((x,false),true)+nonlinearDensity p θ u v Δ ((x,true),true)=
      p ((x,false),true)+p ((x,true),true)-v*Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x := by
  simp only [nonlinearDensity,cellCoefficient,Bool.false_eq_true,↓reduceIte]
  ring

/-- With [the equality `binaryCovariateMass p x = 1`](hyp:hMass), [Computes both original nuisance perturbations on normalized anchor fibers](goal). -/
lemma raw_means_shift {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (x : X)
    (hMass : binaryCovariateMass p x=1) :
    binaryPropensity (nonlinearDensity p θ u v Δ) x=binaryPropensity p x+u*Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x ∧
    rawOutcomeMean (nonlinearDensity p θ u v Δ) x=rawOutcomeMean p x-v*Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x := by
  constructor
  · rw [binaryPropensity,covariate_mass_preserved,hMass,div_one,treatment_mass_shift]
    rw [binaryPropensity,hMass,div_one]
  · rw [rawOutcomeMean,covariate_mass_preserved,hMass,div_one,outcome_mass_shift]
    rw [rawOutcomeMean,hMass,div_one]

/-- Assume [`Θ*(1-u^2)` equals `θ+u*v`](hyp:hΘ); [`s^2` equals `g*(1-g)`](hyp:hs); [`D^2` equals `1`](hyp:hD). Then [Proves the source nonlinear constant-effect factorization from the adjusted slope identity and squared sign profile](goal). -/
lemma scalar_factorization (g q θ Θ u v s D : ℝ)
    (hΘ : Θ*(1-u^2)=θ+u*v) (hs : s^2=g*(1-g)) (hD : D^2=1) :
    (g+u*s*D)*(q-v*s*D+Θ*(1-(g+u*s*D)))=
      g*(q+θ*(1-g))+(u*q-v*g+Θ*u*(1-2*g))*s*D := by
  have hw : (s*D)^2=g*(1-g) := by rw [mul_pow,hs,hD,mul_one]
  linear_combination (g*(1-g))*hΘ-(u*v+Θ*u^2)*hw

/-- Assume [the identity `binaryCovariateMass p x=1`](hyp:hMass), and [nonnegativity `0 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1`](hyp:hg), and [the identity `p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))`](hyp:hFactor), and [the quantitative bound `|u| ≤ 1/2`](hyp:hu), and [the identity `(Δ x)^2=1`](hyp:hΔ). Then [The perturbed raw density has the full scalar-slope treated cell factorization at the same adjusted slope](goal).

The conclusion in notation is `PlmNonlinearComponents.nonlinearDensity p θ u v Δ ((x, true), true) = binaryPropensity (PlmNonlinearComponents.nonlinearDensity p θ u v Δ) x * (PlmLawComponents.rawOutcomeMean (PlmNonlinearComponents.nonlinearDensity p θ u v Δ) x + PlmNonlinearComponents.adjustedSlope θ u v * (1 - binaryPropensity (PlmNonlinearComponents.nonlinearDensity p θ u v Δ) x))`. -/
lemma factorization_preserved {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (x : X)
    (hMass : binaryCovariateMass p x=1) (hg : 0 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1)
    (hFactor : p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x)))
    (hu : |u| ≤ 1/2) (hΔ : (Δ x)^2=1) :
    nonlinearDensity p θ u v Δ ((x,true),true)=binaryPropensity (nonlinearDensity p θ u v Δ) x*
      (rawOutcomeMean (nonlinearDensity p θ u v Δ) x+adjustedSlope θ u v*(1-binaryPropensity (nonlinearDensity p θ u v Δ) x)) := by
  rw [(raw_means_shift p θ u v Δ x hMass).1,(raw_means_shift p θ u v Δ x hMass).2]
  rw [scalar_factorization _ _ _ _ _ _ _ _ (adjusted_slope_identity θ u v hu) (sqrt_variance _ hg).2.2 hΔ]
  simp only [nonlinearDensity,cellCoefficient,↓reduceIte]
  rw [hFactor]

/-- Assume [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable Δ`)](hyp:hΔ). Then [The actual nonlinear density is measurable for every measurable anchor and covariate profile](goal).

In notation: `Measurable (PlmNonlinearComponents.nonlinearDensity p θ u v Δ)`. -/
lemma density_measurable {X : Type*} [MeasurableSpace X] (p : (X × Bool) × Bool → ℝ)
    (hp : Measurable p) (θ u v : ℝ) (Δ : X → ℝ) (hΔ : Measurable Δ) :
    Measurable (nonlinearDensity p θ u v Δ) := by
  have hG : Measurable (fun o : (X × Bool) × Bool => binaryPropensity p o.1.1) := (raw_means_measurable p hp).1.comp (measurable_fst.comp measurable_fst)
  have hQ : Measurable (fun o : (X × Bool) × Bool => rawOutcomeMean p o.1.1) := (raw_means_measurable p hp).2.comp (measurable_fst.comp measurable_fst)
  have hd : MeasurableSet {o : (X × Bool) × Bool | o.1.2=true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  have hy : MeasurableSet {o : (X × Bool) × Bool | o.2=true} := measurableSet_eq_fun measurable_snd measurable_const
  have hC : Measurable (fun o : (X × Bool) × Bool => cellCoefficient (binaryPropensity p o.1.1) (rawOutcomeMean p o.1.1)
      (adjustedSlope θ u v) u v o.1.2 o.2) := by
    dsimp only [cellCoefficient]
    apply Measurable.ite hd
    · apply Measurable.ite hy <;>fun_prop
    · apply Measurable.ite hy <;>fun_prop
  exact hp.add ((hC.mul ((hG.mul (measurable_const.sub hG)).sqrt)).mul (hΔ.comp (measurable_fst.comp measurable_fst)))

/-- For [the real parameter `l, r`](hyp:l,r), [The amplitude expression is min (1/2) (min (l/4) (r/2)); positivity is a separate property when l and r are positive](goal). -/
noncomputable def parameterCap (l r : ℝ) : ℝ := min (1/2) (min (l/4) (r/2))

/-- Assume [`l` is positive](hyp:hl); [`r` is positive](hyp:hr). Then [The common amplitude ceiling is positive whenever the original lower density bound and radius are positive](goal). -/
lemma parameter_cap_positive (l r : ℝ) (hl : 0 < l) (hr : 0 < r) : 0 < parameterCap l r := by
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

/-- Assume [`binaryCovariateMass p x` equals `1`](hyp:hMass); [for every `d y`, `p ((x,d),y)` is nonnegative](hyp:hNonneg); [`|θ|` is at most `1`](hyp:hθ); [`|u|` is at most `1/2`](hyp:hu); [`|v|` is at most `1/2`](hyp:hv); [`|Δ x|` is at most `1`](hyp:hΔ). Then [Bounds the absolute joint density perturbation using the original normalized nonnegative anchor fibers](goal). -/
lemma density_change_bound {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (x : X)
    (hMass : binaryCovariateMass p x=1) (hNonneg : ∀ d y,0 ≤ p ((x,d),y))
    (hθ : |θ| ≤ 1) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) (hΔ : |Δ x| ≤ 1) (d y : Bool) :
    |nonlinearDensity p θ u v Δ ((x,d),y)-p ((x,d),y)| ≤ (3*|u|+|v|)/2 := by
  have hRange := raw_means_range p x hMass hNonneg
  have hC := coefficient_bound (binaryPropensity p x) (rawOutcomeMean p x) (adjustedSlope θ u v) u v hRange.1 hRange.2
    (adjusted_slope_bound θ u v hθ hu hv) d y
  have hS := sqrt_variance _ hRange.1
  have hDiff : nonlinearDensity p θ u v Δ ((x,d),y)-p ((x,d),y)=
      cellCoefficient (binaryPropensity p x) (rawOutcomeMean p x) (adjustedSlope θ u v) u v d y*
        Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x := by dsimp only [nonlinearDensity];ring
  rw [hDiff,abs_mul,abs_mul,abs_of_nonneg hS.1]
  calc
    _ ≤ ((3*|u|+|v|)*(1/2))*1 :=
      mul_le_mul (mul_le_mul hC hS.2.1 hS.1 (by positivity)) hΔ (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- With [strict positivity of `l`](hyp:hl); [for every `(d y : Bool)`, the bound `l ≤ p ((x, d), y)` and the bound `p ((x, d), y) ≤ U`](hyp:hBox); [the equality `binaryCovariateMass p x = 1`](hyp:hMass); [the bound `|θ| ≤ 1`](hyp:hθ); [the equality `Δ x ^ 2 = 1`](hyp:hΔ); [the bound `|u| ≤ PlmNonlinearComponents.parameterCap l r`](hyp:hu); [the bound `|v| ≤ PlmNonlinearComponents.parameterCap l r`](hyp:hv), [The common amplitude ceiling preserves the original local density box and original uniform density-distance radius](goal). -/
lemma density_cell_bounds {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (x : X)
    (l U r : ℝ) (hl : 0 < l) (hBox : ∀ d y,l ≤ p ((x,d),y) ∧ p ((x,d),y) ≤ U)
    (hMass : binaryCovariateMass p x=1) (hθ : |θ| ≤ 1) (hΔ : (Δ x)^2=1)
    (hu : |u| ≤ parameterCap l r) (hv : |v| ≤ parameterCap l r) (d y : Bool) :
    l/2 ≤ nonlinearDensity p θ u v Δ ((x,d),y) ∧ nonlinearDensity p θ u v Δ ((x,d),y) ≤ 2*U ∧
      |nonlinearDensity p θ u v Δ ((x,d),y)-p ((x,d),y)| ≤ r := by
  have hHalf : parameterCap l r ≤ 1/2 := min_le_left _ _
  have hL : parameterCap l r ≤ l/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hR : parameterCap l r ≤ r/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hΔAbs : |Δ x| ≤ 1 := by nlinarith [sq_abs (Δ x),abs_nonneg (Δ x)]
  have hChange := density_change_bound p θ u v Δ x hMass (fun d y => hl.le.trans (hBox d y).1)
    hθ (hu.trans hHalf) (hv.trans hHalf) hΔAbs d y
  have hChangeL : |nonlinearDensity p θ u v Δ ((x,d),y)-p ((x,d),y)| ≤ l/2 := by linarith
  have hDiff := abs_le.mp hChangeL
  exact ⟨by linarith [(hBox d y).1],by linarith [(hBox d y).1,(hBox d y).2,hl],by linarith⟩

/-- Assume [measurability (`Measurable p`)](hyp:hp); [absolute integrability (`Integrable p (binaryReference ↑PX)`)](hyp:hInt); [the almost-everywhere bounds `∀ᵐ (o : (X × Bool) × Bool) ∂binaryReference ↑PX, 0 ≤ p o`](hyp:hNN); [the almost-everywhere identities `∀ᵐ (x : X) ∂↑PX, binaryCovariateMass p x = 1`](hyp:hMass). Then [Constructs a genuine represented probability law with the actual fixed covariate marginal from normalized nonnegative raw cells](goal). -/
lemma probability_of_normalized_cells {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (p : (X × Bool) × Bool → ℝ)
    (hp : Measurable p) (hInt : Integrable p (binaryReference (PX : Measure X)))
    (hNN : ∀ᵐ o ∂binaryReference (PX : Measure X),0 ≤ p o)
    (hMass : ∀ᵐ x ∂(PX : Measure X),binaryCovariateMass p x=1) :
    ∃ P : ProbabilityMeasure ((X × Bool) × Bool),RepresentsDensity (binaryReference (PX : Measure X)) P p ∧
      P.map (measurable_fst.comp measurable_fst).aemeasurable=PX := by
  let μ := binaryReference (PX : Measure X)
  have hTotal : (∫ o,p o ∂μ)=1 := by
    change (∫ o,p o ∂(((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))=1
    rw [integral_prod _ hInt,integral_prod _ hInt.integral_prod_left]
    have hEq : (fun x => ∫ d : Bool,∫ y : Bool,p ((x,d),y) ∂Measure.count ∂Measure.count) =ᵐ[(PX : Measure X)] (fun _ => (1 : ℝ)) := by
      filter_upwards [hMass] with x hx
      simpa only [← PlmLawComponents.covariate_mass_formula,marginalDensity] using hx
    rw [integral_congr_ae hEq]
    simp
  have hProb : IsProbabilityMeasure (μ.withDensity (fun o => ENNReal.ofReal (p o))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hInt hNN,hTotal]
    norm_num
  let P : ProbabilityMeasure ((X × Bool) × Bool) := ⟨μ.withDensity (fun o => ENNReal.ofReal (p o)),hProb⟩
  have hRep : RepresentsDensity μ P p := ⟨hp,hNN,rfl⟩
  have hMarg := GeneralUpperBiasComponents.marginal_represents ((PX : Measure X).prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hRep
  have hCov := GeneralUpperBiasComponents.marginal_represents (PX : Measure X) (Measure.count : Measure Bool)
    (trainingMarginal P) (marginalDensity (Measure.count : Measure Bool) p) hMarg
  have hCovEq : (marginalDensity (Measure.count : Measure Bool) (marginalDensity (Measure.count : Measure Bool) p)) =ᵐ[(PX : Measure X)] (fun _ => (1 : ℝ)) := by
    filter_upwards [hMass] with x hx
    rw [covariate_mass_formula]
    exact hx
  have hCovMeasure : (trainingMarginal (trainingMarginal P) : Measure X)=(PX : Measure X) := by
    rw [← hCov.2.2]
    calc
      _ = (PX : Measure X).withDensity (fun _ => (1 : ℝ≥0∞)) := withDensity_congr_ae (hCovEq.mono fun x hx => by simp only [hx,ENNReal.ofReal_one])
      _ = _ := withDensity_one
  have hCovProb : trainingMarginal (trainingMarginal P)=PX := ProbabilityMeasure.toMeasure_injective hCovMeasure
  exact ⟨P,hRep,(double_marginal P).symm.trans hCovProb⟩


/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p`](hyp:hp), and [the identity `Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX`](hyp:hX), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U`](hyp:hBox), and [the quantitative bound `|θ| ≤ 1`](hyp:hθ), and [the almost-everywhere identities `∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))`](hyp:hFactor), and [the quantitative bound `|u| ≤ parameterCap l r`](hyp:hu), and [the quantitative bound `|v| ≤ parameterCap l r`](hyp:hv), and [measurability of `Δ`](hyp:hΔMeas), and [the almost-everywhere identities `∀ᵐ x ∂(PX : Measure (AteCube K)),(Δ x)^2=1`](hyp:hΔSq). Then [Constructs an actual original-model PLM candidate with its exact nonlinear density, fixed covariate marginal and full local density neighborhood](goal).

The conclusion in notation is `∃ P, RepresentsDensity (binaryReference ↑PX) P (PlmNonlinearComponents.nonlinearDensity p θ u v Δ) ∧ P.map ⋯ = PX ∧ PlmLawCondition PX P ∧ P ∈ applicationLawClass (binaryReference ↑PX) (fun x => True) p r (l / 2) (2 * U)`. -/
lemma nonlinear_candidate {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (l U r : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (θ : ℝ) (hθ : |θ| ≤ 1)
    (hFactor : ∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x)))
    (u v : ℝ) (hu : |u| ≤ parameterCap l r) (hv : |v| ≤ parameterCap l r)
    (Δ : AteCube K → ℝ) (hΔMeas : Measurable Δ) (hΔSq : ∀ᵐ x ∂(PX : Measure (AteCube K)),(Δ x)^2=1) :
    ∃ P : ProbabilityMeasure ((AteCube K × Bool) × Bool),
      RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (nonlinearDensity p θ u v Δ) ∧
      P.map (measurable_fst.comp measurable_fst).aemeasurable=PX ∧ PlmLawCondition PX P ∧
      P ∈ applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) := by
  let μ := binaryReference (PX : Measure (AteCube K))
  let p' := nonlinearDensity p θ u v Δ
  have hMass := covariate_mass_one PX Phat p hp hX
  have hCellsZ := (Measure.ae_ae_of_ae_prod hBox).mono fun _ h => Measure.ae_count_iff.mp h
  have hCellsX := (Measure.ae_ae_of_ae_prod hCellsZ).mono fun _ h => Measure.ae_count_iff.mp h
  have hBoundsX : ∀ᵐ x ∂(PX : Measure (AteCube K)),∀ d y,l/2 ≤ p' ((x,d),y) ∧ p' ((x,d),y) ≤ 2*U ∧ |p' ((x,d),y)-p ((x,d),y)| ≤ r := by
    filter_upwards [hMass,hCellsX,hΔSq] with x hm hbox hdelta
    exact density_cell_bounds p θ u v Δ x l U r hl hbox hm hθ hdelta hu hv
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := (PX : Measure (AteCube K)).prod (Measure.count : Measure Bool)) (ν := (Measure.count : Measure Bool))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (PX : Measure (AteCube K))) (ν := (Measure.count : Measure Bool))).ae hBoundsX)
  have hBounds : ∀ᵐ o ∂μ,l/2 ≤ p' o ∧ p' o ≤ 2*U ∧ |p' o-p o| ≤ r := hLift.mono fun o ho => ho o.1.2 o.2
  have hMeas : Measurable p' := density_measurable p hp.1 θ u v Δ hΔMeas
  have hPositive : ∀ᵐ o ∂μ,0 < p' o := hBounds.mono fun o ho => (half_pos hl).trans_le ho.1
  have hInt : Integrable p' μ := by
    let : IsFiniteMeasure μ := by dsimp only [μ,binaryReference];infer_instance
    apply Integrable.of_bound hMeas.aestronglyMeasurable (2*U)
    filter_upwards [hBounds] with o ho
    rw [Real.norm_eq_abs,abs_of_nonneg ((half_pos hl).le.trans ho.1)]
    exact ho.2.1
  have hMass' : ∀ᵐ x ∂(PX : Measure (AteCube K)),binaryCovariateMass p' x=1 := hMass.mono fun x hx => (covariate_mass_preserved p θ u v Δ x).trans hx
  obtain ⟨P,hRep,hPX⟩ := probability_of_normalized_cells PX p' hMeas hInt (hPositive.mono fun _ h => h.le) hMass'
  have hFactor' : ∀ᵐ x ∂(PX : Measure (AteCube K)),p' ((x,true),true)=binaryPropensity p' x*(rawOutcomeMean p' x+adjustedSlope θ u v*(1-binaryPropensity p' x)) := by
    filter_upwards [hMass,raw_means_range_ae PX Phat p hp hX,hFactor,hΔSq] with x hm hRange hfact hdelta
    exact factorization_preserved p θ u v Δ x hm hRange.1 hfact (hu.trans (min_le_left _ _)) hdelta
  have hPLM := law_condition_of_factorization PX P p' hRep hPX hPositive (adjustedSlope θ u v) hFactor'
  have hDist := AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μ p' p r (hBounds.mono fun o ho => ho.2.2)
  exact ⟨P,hRep,hPX,hPLM,⟨p',hRep,True.intro,hDist,hBounds.mono fun o ho => ⟨ho.1,ho.2.1⟩⟩⟩

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p`](hyp:hp), and [the prescribed covariate marginal and an integrable partially linear residual with constant slope and conditional mean zero (`PlmLawCondition PX Phat`)](hyp:hPLM), and [positivity `0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U`](hyp:hBox), and [positivity `0 < r`](hyp:hr). Then [Original anchor assumptions supply one scalar slope shared by anchor factorization, actual ECC target and every admitted nonlinear candidate](goal).

The conclusion in notation is `0 < PlmNonlinearComponents.parameterCap l r ∧ ∃ θ, |θ| < 1 ∧ (∀ᵐ (x : AteCube K) ∂↑PX, p ((x, true), true) = binaryPropensity p x * (PlmLawComponents.rawOutcomeMean p x + θ * (1 - binaryPropensity p x))) ∧ Definitions.PlmEccTarget PX Phat = θ * ∫ (x : AteCube K), binaryPropensity p x * (1 - binaryPropensity p x) ∂↑PX ∧ ∀ (u v : ℝ), |u| ≤ PlmNonlinearComponents.parameterCap l r → |v| ≤ PlmNonlinearComponents.parameterCap l r → ∀ (Δ : AteCube K → ℝ), Measurable Δ → (∀ᵐ (x : AteCube K) ∂↑PX, Δ x ^ 2 = 1) → ∃ P, RepresentsDensity (binaryReference ↑PX) P (PlmNonlinearComponents.nonlinearDensity p θ u v Δ) ∧ P.map ⋯ = PX ∧ PlmLawCondition PX P ∧ P ∈ applicationLawClass (binaryReference ↑PX) (fun x => True) p r (l / 2) (2 * U)`. -/
lemma original_nonlinear_family {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hPLM : PlmLawCondition PX Phat) (l U r : ℝ)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hr : 0 < r) :
    0 < parameterCap l r ∧ ∃ θ : ℝ,|θ| < 1 ∧
      (∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) ∧
      Definitions.PlmEccTarget PX Phat=θ*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) ∧
      ∀ u v : ℝ,|u| ≤ parameterCap l r → |v| ≤ parameterCap l r →
      ∀ Δ : AteCube K → ℝ,Measurable Δ → (∀ᵐ x ∂(PX : Measure (AteCube K)),(Δ x)^2=1) →
        ∃ P : ProbabilityMeasure ((AteCube K × Bool) × Bool),
          RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (nonlinearDensity p θ u v Δ) ∧
          P.map (measurable_fst.comp measurable_fst).aemeasurable=PX ∧ PlmLawCondition PX P ∧
          P ∈ applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) := by
  have hPos : ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),0 < p o := hBox.2.2.mono fun o ho => hBox.1.trans_le ho.1
  obtain ⟨θ,f,_hf,hReg,hFacts,hTarget⟩ := original_plm_factorization_and_target PX Phat p hp hPos hPLM
  have hθ := slope_bound_of_regression PX p hPos θ f hReg
  refine ⟨parameter_cap_positive l r hBox.1 hr,θ,hθ,hFacts.mono (fun x hx => hx.2),hTarget,?_⟩
  intro u v hu hv Δ hΔ hΔSq
  exact nonlinear_candidate PX Phat p hp hPLM.1 l U r hBox.1 hBox.2.2 θ hθ.le
    (hFacts.mono fun x hx => hx.2) u v hu hv Δ hΔ hΔSq


/-- Assume [nonnegativity `0 ≤ g ∧ g ≤ 1`](hyp:hg), and [the quantitative bound `|D| ≤ 1`](hyp:hD). Then [Bounds nuisance-profile changes using the original square-root variance bound](goal).

The conclusion in notation is `|a * √(g * (1 - g)) * D| ≤ |a| / 2`. -/
lemma profile_product_bound (a g D : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hD : |D| ≤ 1) :
    |a*Real.sqrt (g*(1-g))*D| ≤ |a|/2 := by
  have hS := sqrt_variance g hg
  rw [abs_mul,abs_mul,abs_of_nonneg hS.1]
  calc
    _ ≤ (|a| * (1/2))*1 := mul_le_mul (mul_le_mul_of_nonneg_left hS.2.1 (abs_nonneg a)) hD (abs_nonneg D) (by positivity)
    _ = _ := by ring

/-- Assume [the nonnegative radius `ε`](hyp:ε); [for almost every `o ∂(P : Measure E)`, `|f o-g o|` is at most `(ε : ℝ)`](hyp:h). Then [An almost-everywhere residual bound controls the exact original L2 error under the same actual probability law](goal). -/
lemma l2_error_le_of_ae_bound {E : Type*} [MeasurableSpace E] (P : ProbabilityMeasure E)
    (f g : E → ℝ) (ε : ℝ≥0) (h : ∀ᵐ o ∂(P : Measure E),|f o-g o| ≤ (ε : ℝ)) :
    l2Error (P : Measure E) f g ≤ (ε : ℝ≥0∞) := by
  unfold l2Error
  calc
    _ ≤ eLpNorm (fun _ : E => (ε : ℝ)) 2 (P : Measure E) := eLpNorm_mono_ae
      (h.mono fun x hx => by change |f x-g x| ≤ |(ε : ℝ)|;exact hx.trans (le_abs_self _))
    _ = _ := by
      rw [eLpNorm_const' (ε : ℝ) (by norm_num) (by norm_num)]
      simp

/-- With [the equality `P.map ⋯ = PX`](hyp:hX); [the assertion `φ x` holding almost everywhere under `↑PX`](hyp:h), [Pulls an almost-everywhere covariate property back to the actual joint law with that fixed marginal](goal). -/
lemma fixed_covariate_pullback {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (φ : X → Prop) (h : ∀ᵐ x ∂(PX : Measure X),φ x) :
    ∀ᵐ o ∂(P : Measure ((X × Bool) × Bool)),φ o.1.1 := by
  apply ae_of_ae_map (μ := (P : Measure ((X × Bool) × Bool))) (f := fun o : (X × Bool) × Bool => o.1.1)
    (p := φ) (measurable_fst.comp measurable_fst).aemeasurable
  change ∀ᵐ x ∂(P.map (measurable_fst.comp measurable_fst).aemeasurable : Measure X),φ x
  rw [hX]
  exact h

/-- Assume [`p` represents the density of `Phat` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hp); [`Phat.map (measurable_fst.comp measurable_fst).aemeasurable` equals `PX`](hyp:hX); [`(nonlinearDensity p θ u v Δ)` represents the density of `P` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hRep); [`P.map (measurable_fst.comp measurable_fst).aemeasurable` equals `PX`](hyp:hPX); [for almost every `x ∂(PX : Measure (AteCube K))`, `(Δ x)^2` equals `1`](hyp:hΔSq); [the nonnegative radiuss `εg εq`](hyp:εg,εq); [`|u|/2` is at most `(εg : ℝ)`](hyp:hεg); [`|v|/2` is at most `(εq : ℝ)`](hyp:hεq). Then [Both original selected nuisance errors are bounded in the actual candidate-law L2 norms, including zero amplitudes and arbitrarily small radii](goal). -/
lemma candidate_nuisance_errors {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX) (θ u v : ℝ) (Δ : AteCube K → ℝ)
    (hRep : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (nonlinearDensity p θ u v Δ))
    (hPX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (hΔSq : ∀ᵐ x ∂(PX : Measure (AteCube K)),(Δ x)^2=1) (εg εq : ℝ≥0)
    (hεg : |u|/2 ≤ (εg : ℝ)) (hεq : |v|/2 ≤ (εq : ℝ)) :
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmG PX P o.1.1) (fun o => plmG PX Phat o.1.1) ≤ (εg : ℝ≥0∞) ∧
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmQ PX P o.1.1) (fun o => plmQ PX Phat o.1.1) ≤ (εq : ℝ≥0∞) := by
  have hAnchor := actual_plm_means PX Phat p hp
  have hCandidate := actual_plm_means PX P (nonlinearDensity p θ u v Δ) hRep
  have hBounds : ∀ᵐ x ∂(PX : Measure (AteCube K)),|plmG PX P x-plmG PX Phat x| ≤ (εg : ℝ) ∧
      |plmQ PX P x-plmQ PX Phat x| ≤ (εq : ℝ) := by
    filter_upwards [hAnchor.1,hAnchor.2,hCandidate.1,hCandidate.2,covariate_mass_one PX Phat p hp hX,
      raw_means_range_ae PX Phat p hp hX,hΔSq] with x hga hqa hgc hqc hm hRange hdelta
    have hD : |Δ x| ≤ 1 := by nlinarith [sq_abs (Δ x),abs_nonneg (Δ x)]
    have hShift := raw_means_shift p θ u v Δ x hm
    have hGDiff : plmG PX P x-plmG PX Phat x=u*Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x := by rw [hgc,hga,hShift.1];ring
    have hQDiff : plmQ PX P x-plmQ PX Phat x=-(v*Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x) := by rw [hqc,hqa,hShift.2];ring
    constructor
    · rw [hGDiff]
      exact (profile_product_bound _ _ _ hRange.1 hD).trans hεg
    · rw [hQDiff,abs_neg]
      exact (profile_product_bound _ _ _ hRange.1 hD).trans hεq
  have hPull := fixed_covariate_pullback PX P hPX _ hBounds
  exact ⟨l2_error_le_of_ae_bound P _ _ εg (hPull.mono fun o ho => ho.1),
    l2_error_le_of_ae_bound P _ _ εq (hPull.mono fun o ho => ho.2)⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference ↑PX) Phat p`)](hyp:hp); [the prescribed covariate marginal and a constant scalar slope with a measurable baseline whose integrable binary residual has zero conditional mean given treatment and covariates (`PlmLawCondition PX Phat`)](hyp:hPLM); [the numerical bounds `0 < l ∧ l ≤ U ∧ ∀ᵐ (o : (AteCube K × Bool) × Bool) ∂binaryReference ↑PX, l ≤ p o ∧ p o ≤ U`](hyp:hBox); [positivity of `r`](hyp:hr). Then [The same fixed source slope supplies genuine candidates in the exact original fitted PLM neighborhood and local density class for every admitted amplitude and radius](goal). -/
lemma original_fitted_nonlinear_family {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hPLM : PlmLawCondition PX Phat) (l U r : ℝ)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hr : 0 < r) :
    0 < parameterCap l r ∧ ∃ θ : ℝ,|θ| < 1 ∧
      (∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) ∧
      Definitions.PlmEccTarget PX Phat=θ*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) ∧
      ∀ u v : ℝ,|u| ≤ parameterCap l r → |v| ≤ parameterCap l r →
      ∀ εg εq : ℝ≥0,|u|/2 ≤ (εg : ℝ) → |v|/2 ≤ (εq : ℝ) →
      ∀ Δ : AteCube K → ℝ,Measurable Δ → (∀ᵐ x ∂(PX : Measure (AteCube K)),(Δ x)^2=1) →
        ∃ P : ProbabilityMeasure ((AteCube K × Bool) × Bool),
          RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (nonlinearDensity p θ u v Δ) ∧
          P.map (measurable_fst.comp measurable_fst).aemeasurable=PX ∧
          P ∈ plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) := by
  obtain ⟨hCap,θ,hθ,hFactor,hTarget,hAll⟩ := original_nonlinear_family PX Phat p hp hPLM l U r hBox hr
  refine ⟨hCap,θ,hθ,hFactor,hTarget,?_⟩
  intro u v hu hv εg εq hεg hεq Δ hΔ hΔSq
  obtain ⟨P,hRep,hPX,hPLMP,hLocal⟩ := hAll u v hu hv Δ hΔ hΔSq
  have hErr := candidate_nuisance_errors PX Phat P p hp hPLM.1 θ u v Δ hRep hPX hΔSq εg εq hεg hεq
  exact ⟨P,hRep,hPX,⟨⟨hPLMP,hErr.1,hErr.2⟩,hLocal⟩⟩


/-- Assume [the equality `s ^ 2 = g * (1 - g)`](hyp:hs); [the equality `D ^ 2 = 1`](hyp:hD). Then [Computes the exact perturbed treatment variance with its source linear balance term](goal).

In notation: `(g + u * s * D) * (1 - (g + u * s * D)) = (1 - u ^ 2) * (g * (1 - g)) + u * (s * (1 - 2 * g) * D)`. -/
lemma scalar_variance_shift (g u s D : ℝ) (hs : s^2=g*(1-g)) (hD : D^2=1) :
    (g+u*s*D)*(1-(g+u*s*D))=(1-u^2)*(g*(1-g))+u*(s*(1-2*g)*D) := by
  have hw : (s*D)^2=g*(1-g) := by rw [mul_pow,hs,hD,mul_one]
  linear_combination -u^2*hw

/-- With [`p` representing the density of `Phat` relative to `(binaryReference ↑PX)`](hyp:hp); [the equality `Phat.map ⋯ = PX`](hyp:hX); [measurability of `Δ`](hyp:hMeas); [for almost every `x` under `↑PX`, the equality `Δ x ^ 2 = 1`](hyp:hSq), [The source weighted sign profile is absolutely integrable before applying the balance condition](goal). -/
lemma balance_weight_integrable {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (Δ : X → ℝ) (hMeas : Measurable Δ) (hSq : ∀ᵐ x ∂(PX : Measure X),(Δ x)^2=1) :
    Integrable (fun x => Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)*Δ x) (PX : Measure X) := by
  have hg := (raw_means_measurable p hp.1).1
  apply Integrable.of_bound (show AEStronglyMeasurable (fun x => Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)*Δ x) (PX : Measure X) from
    (show Measurable (fun x => Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)*Δ x) by fun_prop).aestronglyMeasurable) 1
  filter_upwards [raw_means_range_ae PX Phat p hp hX,hSq] with x hx hs
  have hD : |Δ x| ≤ 1 := by nlinarith [sq_abs (Δ x),abs_nonneg (Δ x)]
  have hA : |1-2*binaryPropensity p x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1.2],by linarith [hx.1.1]⟩
  change |Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)*Δ x| ≤ 1
  calc
    _ = |(1-2*binaryPropensity p x)*Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*Δ x| := by congr 1;ring
    _ ≤ |1-2*binaryPropensity p x|/2 := profile_product_bound _ _ _ hx.1 hD
    _ ≤ 1 := by linarith

/-- Assume [`p` represents the density of `P` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hp); [`P.map (measurable_fst.comp measurable_fst).aemeasurable` equals `PX`](hyp:hX); [for almost every `x ∂(PX : Measure (AteCube K))`, `p ((x,true),true)` equals `binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))`](hyp:hFactor). Then [Identifies the original actual ECC target at any represented fixed-marginal scalar-factorized law](goal). -/
lemma target_of_factorization {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) (θ : ℝ)
    (hFactor : ∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) :
    Definitions.PlmEccTarget PX P=θ*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
  rw [(actual_target_raw_integral PX P p hp hX).2.2]
  calc
    _ = ∫ x,θ*(binaryPropensity p x*(1-binaryPropensity p x)) ∂(PX : Measure (AteCube K)) := by
      apply integral_congr_ae
      filter_upwards [hFactor] with x hx
      rw [hx]
      ring
    _ = _ := integral_const_mul _ _

/-- With [`p` representing the density of `Phat` relative to `(binaryReference ↑PX)`](hyp:hp); [the equality `Phat.map ⋯ = PX`](hyp:hX); [for almost every `x` under `↑PX`, the equality `p ((x, true), true) = binaryPropensity p x * (PlmLawComponents.rawOutcomeMean p x + θ * (1 - binaryPropensity p x))`](hyp:hFactor); [the bound `|u| ≤ 1 / 2`](hyp:hu); [measurability of `Δ`](hyp:hMeas); [for almost every `x` under `↑PX`, the equality `Δ x ^ 2 = 1`](hyp:hSq); [the equality `∫ (x : AteCube K), √(binaryPropensity p x * (1 - binaryPropensity p x)) * (1 - 2 * binaryPropensity p x) * Δ x ∂↑PX = 0`](hyp:hBalanced); [`(PlmNonlinearComponents.nonlinearDensity p θ u v Δ)` representing the density of `P` relative to `(binaryReference ↑PX)`](hyp:hRep); [the equality `P.map ⋯ = PX`](hyp:hPX), [A balanced source profile yields the exact actual ECC target change u times v times the original treatment variance](goal). -/
lemma nonlinear_target_separation {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (θ : ℝ) (hFactor : ∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x)))
    (u v : ℝ) (hu : |u| ≤ 1/2) (Δ : AteCube K → ℝ) (hMeas : Measurable Δ)
    (hSq : ∀ᵐ x ∂(PX : Measure (AteCube K)),(Δ x)^2=1)
    (hBalanced : (∫ x,Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)*Δ x ∂(PX : Measure (AteCube K)))=0)
    (hRep : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (nonlinearDensity p θ u v Δ))
    (hPX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    let S := ∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))
    Definitions.PlmEccTarget PX P=(θ+u*v)*S ∧ Definitions.PlmEccTarget PX P-Definitions.PlmEccTarget PX Phat=u*v*S := by
  dsimp only
  let p' := nonlinearDensity p θ u v Δ
  have hFactor' : ∀ᵐ x ∂(PX : Measure (AteCube K)),p' ((x,true),true)=binaryPropensity p' x*(rawOutcomeMean p' x+adjustedSlope θ u v*(1-binaryPropensity p' x)) := by
    filter_upwards [covariate_mass_one PX Phat p hp hX,raw_means_range_ae PX Phat p hp hX,hFactor,hSq] with x hm hx hf hs
    exact factorization_preserved p θ u v Δ x hm hx.1 hf hu hs
  have hVar : (fun x => binaryPropensity p' x*(1-binaryPropensity p' x)) =ᵐ[(PX : Measure (AteCube K))]
      (fun x => (1-u^2)*(binaryPropensity p x*(1-binaryPropensity p x))+u*(Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)*Δ x)) := by
    filter_upwards [covariate_mass_one PX Phat p hp hX,raw_means_range_ae PX Phat p hp hX,hSq] with x hm hx hs
    rw [(raw_means_shift p θ u v Δ x hm).1]
    exact scalar_variance_shift _ _ _ _ (sqrt_variance _ hx.1).2.2 hs
  have hI := variance_integrable PX Phat p hp hX
  have hB := balance_weight_integrable PX Phat p hp hX Δ hMeas hSq
  have hVarIntegral : (∫ x,binaryPropensity p' x*(1-binaryPropensity p' x) ∂(PX : Measure (AteCube K)))=
      (1-u^2)*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
    rw [integral_congr_ae hVar,integral_add (hI.const_mul (1-u^2)) (hB.const_mul u),integral_const_mul,integral_const_mul,hBalanced]
    ring
  have hTarget := target_of_factorization PX P p' hRep hPX (adjustedSlope θ u v) hFactor'
  have hValue : Definitions.PlmEccTarget PX P=(θ+u*v)*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
    rw [hTarget,hVarIntegral,← mul_assoc,adjusted_slope_identity θ u v hu]
  refine ⟨hValue,?_⟩
  rw [hValue,target_of_factorization PX Phat p hp hX θ hFactor]
  ring


/-- [Opposite sign profiles center the nonlinear density exactly at the original anchor density](goal). -/
lemma opposite_profiles_center {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (o : (X × Bool) × Bool) :
    nonlinearDensity p θ u v Δ o+nonlinearDensity p θ u v (fun x => -Δ x) o=2*p o := by
  dsimp only [nonlinearDensity]
  ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint uniform_profile_density_mean in PlmNonlinearComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the pointwise identities or nonvanishing requirements `∀ (a : A) (x : X), Δ (e a) x = -Δ a x`](hyp:hFlip). Then [A finite uniform sign symmetry gives the exact pointwise anchor density as the actual prior density mean](goal).

In notation: `∫ (a : A), PlmNonlinearComponents.nonlinearDensity p θ u v (Δ a) o ∂(PMF.uniformOfFintype A).toMeasure = p o`. -/
lemma uniform_profile_density_mean {X A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : A → X → ℝ) (e : A ≃ A)
    (hFlip : ∀ a x,Δ (e a) x= -Δ a x) (o : (X × Bool) × Bool) :
    (∫ a,nonlinearDensity p θ u v (Δ a) o ∂(PMF.uniformOfFintype A).toMeasure)=p o := by
  apply UniformSymmetryComponents.uniform_integral_of_central_symmetry e
  intro a
  have hEq : Δ (e a)=fun x => -Δ a x := funext (hFlip a)
  rw [hEq]
  exact opposite_profiles_center p θ u v (Δ a) o

/-- With [`p` represents the density of `Phat` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hp); [the actual covariate law equaling PX and existence of a law-specific scalar slope and measurable baseline whose binary-outcome residual is integrable and has conditional expectation zero given covariates and treatment](hyp:hPLM); [`l` is positive and `l` is at most `U` and for almost every `o ∂binaryReference (PX : Measure (AteCube K))`, `l` is at most `p o` and `p o` is at most `U`](hyp:hBox); [`r` is positive](hyp:hr), [The amplitude cap is positive and one anchor slope θ with absolute value below one gives the displayed treated-cell identity almost everywhere. Every two amplitudes within that cap and within twice the corresponding nuisance radii, and every measurable sign profile with square one almost everywhere and the stated weighted balancing integral zero, yield an actual represented nonlinear PLM law with covariate marginal PX. That law belongs to both the fitted nuisance class and the original local density class, and its actual ECC target shift is exactly the product of the amplitudes times the anchor average treatment variance](goal).

One original anchor slope supplies genuine fitted PLM candidates and the exact actual ECC separation for every admitted balanced source profile. -/
lemma original_balanced_fitted_family {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hPLM : PlmLawCondition PX Phat) (l U r : ℝ)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hr : 0 < r) :
    0 < parameterCap l r ∧ ∃ θ : ℝ,|θ| < 1 ∧
      (∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) ∧
      ∀ u v : ℝ,|u| ≤ parameterCap l r → |v| ≤ parameterCap l r →
      ∀ εg εq : ℝ≥0,|u|/2 ≤ (εg : ℝ) → |v|/2 ≤ (εq : ℝ) →
      ∀ Δ : AteCube K → ℝ,Measurable Δ → (∀ᵐ x ∂(PX : Measure (AteCube K)),(Δ x)^2=1) →
      (∫ x,Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)*Δ x ∂(PX : Measure (AteCube K)))=0 →
        ∃ P : ProbabilityMeasure ((AteCube K × Bool) × Bool),
          RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (nonlinearDensity p θ u v Δ) ∧
          P.map (measurable_fst.comp measurable_fst).aemeasurable=PX ∧
          P ∈ plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) ∧
          Definitions.PlmEccTarget PX P-Definitions.PlmEccTarget PX Phat=
            u*v*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
  obtain ⟨hCap,θ,hθ,hFactor,_hTarget,hAll⟩ := original_fitted_nonlinear_family PX Phat p hp hPLM l U r hBox hr
  refine ⟨hCap,θ,hθ,hFactor,?_⟩
  intro u v hu hv εg εq hεg hεq Δ hMeas hSq hBalanced
  obtain ⟨P,hRep,hPX,hMem⟩ := hAll u v hu hv εg εq hεg hεq Δ hMeas hSq
  have hSep := nonlinear_target_separation PX Phat P p hp hPLM.1 θ hFactor u v (hu.trans (min_le_left _ _))
    Δ hMeas hSq hBalanced hRep hPX
  exact ⟨P,hRep,hPX,hMem,hSep.2⟩

end Papers.GeneralFunctional.PlmNonlinearComponents
