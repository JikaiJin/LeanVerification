module
public import Papers.CateLrNov22.Prior.Helpers.FeatureGeometry
public import Papers.CateLrNov22.Prior.Helpers.VectorBernsteinProof
public import StatLean.ConcentrationInequalities.Orlicz.Bernstein
public import StatLean.ConcentrationInequalities.Orlicz.Product
public import StatLean.ConcentrationInequalities.Orlicz.Triangle

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators
/-- If [the feature map is measurable](hyp:heta) and [its whitened features are isotropic](hyp:hiso),
then [every squared directional projection of the whitened features is integrable and has mean
equal to the squared norm of its direction](goal). -/
lemma whitened_projection_second_moment {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] {k : ℕ}
    (eta : X → Euclid k) (heta : Measurable eta)
    (hiso : assumption_eta_tails_isotropy PX eta) (omega : Euclid k) :
    Integrable (fun x => (inner ℝ omega (whitenedFeature PX eta x))^2) PX ∧
      (∫ x, (inner ℝ omega (whitenedFeature PX eta x))^2 ∂PX) = ‖omega‖^2 := by
  have hz : Measurable (whitenedFeature PX eta) := by
    unfold whitenedFeature
    fun_prop
  have hcov : featureCovariance PX (whitenedFeature PX eta) = 1 := by
    ext i j
    exact hiso i j
  have hpos : assumption_lr_blp_feature_covariance PX (whitenedFeature PX eta) := by
    unfold assumption_lr_blp_feature_covariance
    rw [hcov]
    exact Matrix.PosDef.one
  refine ⟨(feature_prediction_memLp PX _ hz hpos omega).integrable_sq, ?_⟩
  rw [feature_prediction_second_moment PX _ hz hpos omega, hcov,
    EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.one_apply, pow_two]

/-- [There is a universal positive constant such that, for measurable features satisfying isotropy,
directional sub-Gaussian tails, and the characterization of each directional sub-Gaussian norm
as the infimum of positive scales making the exponential square moment at most two, every unit direction whose
squared whitened projection minus one has subexponential norm at most a positive K satisfies
the following bound: for every positive tau and sample size n at least one, the absolute sample
average of that centered squared projection is at most C K times the sum of the square root of
tau divided by n and tau divided by n, with probability at least one minus twice exp of minus tau](goal).

Wainwright (2019), High-Dimensional Statistics, Chapter 2, Bernstein inequality;
handle cite:wainwright2019high, DOI 10.1017/9781108627771.
Raw scalar engine bridge: the host supplies a positive psi1 bound. -/
lemma projection_square_bernstein_of_norm_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (k : ℕ) (eta : X → Euclid k) (K2 : ℝ),
      Measurable eta → assumption_eta_tails_isotropy PX eta →
      assumption_eta_tails_subgaussian PX eta K2 → assumption_pin_16 PX eta →
    ∀ (omega : Euclid k) (tau K : ℝ), ‖omega‖ = 1 → 0 < tau → 0 < K →
      subExponentialNorm (fun x => (inner ℝ omega (whitenedFeature PX eta x))^2-1) PX ≤ ENNReal.ofReal K →
    ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (1-2*Real.exp (-tau)) ≤
      sampleLaw PX n {s | |(n : ℝ)⁻¹ * ∑ i, ((inner ℝ omega (whitenedFeature PX eta (s i)))^2-1)| ≤
        C*K*(Real.sqrt (tau/n)+tau/n)} := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro X _ PX _ k eta K2 heta hiso htail hpin omega tau K homega htau hK hnorm n hn
  let Z : X → ℝ := fun x => (inner ℝ omega (whitenedFeature PX eta x))^2-1
  have hZ : Measurable Z := by
    dsimp [Z]
    unfold whitenedFeature
    fun_prop
  obtain ⟨hsecond, hmoment⟩ := whitened_projection_second_moment PX eta heta hiso omega
  have hmean : (∫ x, Z x ∂PX) = 0 := by
    dsimp only [Z]
    rw [integral_sub hsecond (integrable_const 1), hmoment, homega]
    simp
  let mu := sampleLaw PX n
  let : IsProbabilityMeasure mu := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => PX)))
  let W : Fin n → (Fin n → X) → ℝ := fun i s => Z (s i)
  let bounds : Fin n → ℝ≥0 := fun _ => NNReal.mk K hK.le
  have hmeas (i : Fin n) : Measurable (W i) := by fun_prop
  have hindep : ProbabilityTheory.iIndepFun W mu :=
    ProbabilityTheory.iIndepFun_pi (fun _ => hZ.aemeasurable)
  have hm (i : Fin n) : (∫ s, W i s ∂mu) = 0 := by
    have hi := integral_map (μ := mu) (measurable_pi_apply i).aemeasurable
      (hZ.aestronglyMeasurable (μ := mu.map (Function.eval i)))
    have hp : mu.map (fun s => s i) = PX :=
      (measurePreserving_eval (fun _ : Fin n => PX) i).map_eq
    rw [hp] at hi
    exact hi.symm.trans hmean
  have hb (i : Fin n) : subExponentialNorm (W i) mu ≤ (bounds i : ℝ≥0∞) := by
    apply subExponentialNorm_le_of_lintegral_exp_abs_le_two (show 0 < bounds i from hK)
    have hx := lintegral_exp_abs_le_two_of_subExponentialNorm_le hZ.aemeasurable
      (K := (NNReal.mk K hK.le : ℝ≥0)) hK (by
        simpa only [ENNReal.ofReal_eq_coe_nnreal hK.le] using hnorm)
    rw [show (∫⁻ s, ENNReal.ofReal (Real.exp (|W i s| / (bounds i : ℝ))) ∂mu) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (|Z x| / K)) ∂PX from
      (measurePreserving_eval (fun _ : Fin n => PX) i).lintegral_comp
        (f := fun x => ENNReal.ofReal (Real.exp (|Z x| / K))) (by fun_prop)]
    exact hx
  let t := 4*K*(Real.sqrt ((n : ℝ)*tau)+tau)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htail := bernstein_subexponential (μ := mu) (by omega : 0 < n)
    hmeas hindep hm (fun _ => hK) hb ht
  have hsup : Finset.univ.sup bounds = (NNReal.mk K hK.le : ℝ≥0) :=
    Finset.sup_const ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _
  have hsum : (∑ i : Fin n, (bounds i : ℝ)^2) = (n : ℝ)*K^2 := by simp [bounds]
  rw [hsum, hsup] at htail
  have hprob : mu {s | t ≤ |∑ i, W i s|} ≤ ENNReal.ofReal (2*Real.exp (-tau)) := by
    apply htail.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    simpa only [t, NNReal.coe_mk, mul_assoc] using
      neg_le_neg (VectorBernstein.scalar_threshold_min (n : ℝ) K tau hnR hK htau.le)
  have hscale : (n : ℝ)⁻¹*t = 4*K*(Real.sqrt (tau/n)+tau/n) := by
    have hsqrt : (n : ℝ)⁻¹*Real.sqrt ((n : ℝ)*tau) = Real.sqrt (tau/n) := by
      rw [Real.sqrt_mul hnR.le, Real.sqrt_div htau.le]
      have he := Real.sqrt_div_self (x := (n : ℝ))
      calc
        _ = Real.sqrt tau*(Real.sqrt (n : ℝ)/(n : ℝ)) := by ring
        _ = _ := by rw [he]; ring
    dsimp only [t]
    calc
      _ = 4*K*((n : ℝ)⁻¹*Real.sqrt ((n : ℝ)*tau)+tau/n) := by ring
      _ = _ := by rw [hsqrt]
  let E : Set (Fin n → X) := {s | |(n : ℝ)⁻¹*∑ i, W i s| ≤ 4*K*(Real.sqrt (tau/n)+tau/n)}
  have hE : MeasurableSet E := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have hbad : mu Eᶜ ≤ ENNReal.ofReal (2*Real.exp (-tau)) := by
    apply (measure_mono (show Eᶜ ⊆ {s | t ≤ |∑ i, W i s|} from ?_)).trans hprob
    intro s hs
    change ¬ |(n : ℝ)⁻¹*∑ i, W i s| ≤ _ at hs
    have h := lt_of_not_ge hs
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le), ← hscale] at h
    exact (lt_of_mul_lt_mul_left h (inv_nonneg.mpr hnR.le)).le
  change ENNReal.ofReal (1-2*Real.exp (-tau)) ≤ mu E
  rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  apply tsub_le_iff_right.mpr
  calc
    1 = mu E + mu Eᶜ := by simpa using (measure_add_measure_compl (μ := mu) hE).symm
    _ ≤ _ := add_le_add_right hbad _

/-- [There is a universal positive constant C such that, for measurable features satisfying isotropy,
directional sub-Gaussian tails with parameter K2, and the characterization of each directional
sub-Gaussian norm as the infimum of positive scales making the exponential square moment at most two,
the subexponential norm of every unit-direction squared whitened projection minus one
is at most C times K2 squared](goal).

Host calculation from isotropy and directional sub-Gaussian tails.
This norm estimate is separate from the cited scalar concentration theorem. -/
lemma projection_square_subexponential : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (k : ℕ) (eta : X → Euclid k) (K2 : ℝ),
      Measurable eta → assumption_eta_tails_isotropy PX eta →
      assumption_eta_tails_subgaussian PX eta K2 → assumption_pin_16 PX eta →
    ∀ omega : Euclid k, ‖omega‖ = 1 →
      subExponentialNorm (fun x => (inner ℝ omega (whitenedFeature PX eta x))^2-1) PX ≤
        ENNReal.ofReal (C*K2^2) := by
  refine ⟨3, by norm_num, ?_⟩
  intro X _ PX _ k eta K2 heta hiso htail hpin omega homega
  have hZ : Measurable (fun x => inner ℝ omega (whitenedFeature PX eta x)) := by
    unfold whitenedFeature
    fun_prop
  have hc : subExponentialNorm (fun _ : X => (-1 : ℝ)) PX ≤ ENNReal.ofReal 2 := by
    norm_num only [ENNReal.ofReal_ofNat]
    apply subExponentialNorm_le_of_lintegral_exp_abs_le_two (K := (2 : ℝ≥0)) (by norm_num)
    have he : Real.exp (1/2 : ℝ) ≤ 2 := by
      have h := Real.exp_le_two_add_div_two_sub (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h
      linarith
    simpa using ENNReal.ofReal_le_ofReal he
  calc
    _ ≤ subExponentialNorm (fun x => (inner ℝ omega (whitenedFeature PX eta x))^2) PX +
        subExponentialNorm (fun _ : X => (-1 : ℝ)) PX := by
      simpa only [sub_eq_add_neg] using
        subExponentialNorm_add_le (hZ.pow_const 2).aemeasurable measurable_const.aemeasurable
    _ ≤ (ENNReal.ofReal K2)^2 + ENNReal.ofReal 2 := by
      rw [subExponentialNorm_sq]
      exact add_le_add (pow_le_pow_left' (htail.2 omega homega) 2) hc
    _ ≤ ENNReal.ofReal (3*K2^2) := by
      rw [← ENNReal.ofReal_pow (by linarith [htail.1] : 0 ≤ K2),
        ← ENNReal.ofReal_add (sq_nonneg K2) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [htail.1]


/-- [There is a universal positive constant C such that, for measurable features satisfying isotropy,
directional sub-Gaussian tails with parameter K2, and the characterization of each directional
sub-Gaussian norm as the infimum of positive scales making the exponential square moment at most two,
every unit direction, positive tau, and sample size n at least one obey the following bound:
the absolute sample average of the squared whitened projection minus one is at most
C times K2 squared times the sum of the square root of tau divided by n and tau divided by n,
with probability at least one minus twice exp of minus tau](goal).

Wainwright (2019), High-Dimensional Statistics, Chapter 2, Proposition 2.9
and independent-sum bound (2.18), handle cite:wainwright2019high,
DOI 10.1017/9781108627771. The host norm estimate is derived separately. -/
lemma lr_blp_bernstein : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (k : ℕ) (eta : X → Euclid k) (K2 : ℝ),
      Measurable eta → assumption_eta_tails_isotropy PX eta →
      assumption_eta_tails_subgaussian PX eta K2 → assumption_pin_16 PX eta →
    ∀ (omega : Euclid k) (tau : ℝ), ‖omega‖ = 1 → 0 < tau →
      ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (1-2*Real.exp (-tau)) ≤
        sampleLaw PX n {s | |(n : ℝ)⁻¹ * ∑ i, ((inner ℝ omega (whitenedFeature PX eta (s i)))^2-1)| ≤
          C*K2^2*(Real.sqrt (tau/n)+tau/n)} := by
  obtain ⟨CB, hCB, hbernstein⟩ := projection_square_bernstein_of_norm_bound
  obtain ⟨CS, hCS, hsubexp⟩ := projection_square_subexponential
  refine ⟨CB*CS, mul_pos hCB hCS, ?_⟩
  intro X _ PX _ k eta K2 heta hiso htail hpin omega tau homega htau n hn
  have hK2 : 0 < K2 := lt_of_lt_of_le zero_lt_one htail.1
  have hK : 0 < CS*K2^2 := mul_pos hCS (sq_pos_of_pos hK2)
  simpa only [mul_assoc] using hbernstein X PX k eta K2 heta hiso htail hpin
    omega tau (CS*K2^2) homega htau hK
    (hsubexp X PX k eta K2 heta hiso htail hpin omega homega) n hn
end Papers.CateLrNov22.Prior
