module
public import Papers.CateLrNov22.Prior.Helpers.CitedBernstein
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Whitened empirical Gram control for the BLP normal equations.

The quarter-net argument and scalar Bernstein bound follow the Gram-matrix
step of the proof of Proposition lr-blp. All maps use the actual sample.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

/-- For [sample vectors Z](hyp:Z), the [empirical Gram operator](goal) maps a vector to the sample average
of its inner product with each sample vector times that sample vector; it is zero for an empty sample. -/
def blpEmpiricalGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (Z : Fin n → E) : E →L[ℝ] E :=
  (n : ℝ)⁻¹ • ∑ i, (innerSL ℝ (Z i)).smulRight (Z i)

/-- [Applying the empirical Gram operator to v gives the sample average of each sample vector
multiplied by its inner product with v](goal). -/
lemma blpEmpiricalGram_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (Z : Fin n → E) (v : E) :
    blpEmpiricalGram Z v = (n : ℝ)⁻¹ • ∑ i, inner ℝ (Z i) v • Z i := by
  simp [blpEmpiricalGram]

/-- [The empirical Gram operator formed from any finite collection of vectors is symmetric](goal). -/
lemma blpEmpiricalGram_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (Z : Fin n → E) :
    (blpEmpiricalGram Z).IsSymmetric := by
  intro u v
  change inner ℝ (blpEmpiricalGram Z u) v = inner ℝ u (blpEmpiricalGram Z v)
  simp only [blpEmpiricalGram_apply, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm u (Z i)]
  ring

/-- If [A is symmetric](hyp:hA), [every vector in the finite set s has unit norm](hyp:hunit),
[every unit vector is within distance one quarter of s](hyp:hcover), [t is nonnegative](hyp:ht),
and [the absolute quadratic form of A is at most t on s](hyp:hbound), then [the operator norm of A is at most 2t](goal). -/
lemma blp_quarter_net_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (s : Finset E) (hunit : ∀ v ∈ s, ‖v‖ = 1)
    (hcover : ∀ u : E, ‖u‖ = 1 → ∃ v ∈ s, ‖u-v‖ ≤ (1/4 : ℝ))
    (t : ℝ) (ht : 0 ≤ t) (hbound : ∀ v ∈ s, |inner ℝ v (A v)| ≤ t) :
    ‖A‖ ≤ 2*t := by
  have hu (u : E) (hu : ‖u‖ = 1) : |inner ℝ u (A u)| ≤ t + ‖A‖/2 := by
    obtain ⟨v, hv, huv⟩ := hcover u hu
    have hv1 := hunit v hv
    have hid : inner ℝ u (A u) = inner ℝ v (A v) +
        inner ℝ (u-v) (A u) + inner ℝ v (A (u-v)) := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    have h1 : |inner ℝ (u-v) (A u)| ≤ ‖A‖/4 := by
      calc
        _ ≤ ‖u-v‖ * ‖A u‖ := abs_real_inner_le_norm _ _
        _ ≤ (1/4 : ℝ) * (‖A‖*‖u‖) :=
          mul_le_mul huv (A.le_opNorm u) (norm_nonneg _) (by norm_num)
        _ = _ := by rw [hu]; ring
    have h2 : |inner ℝ v (A (u-v))| ≤ ‖A‖/4 := by
      calc
        _ ≤ ‖v‖ * ‖A (u-v)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖*‖u-v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖v‖ * (‖A‖*(1/4 : ℝ)) := by gcongr
        _ = _ := by rw [hv1]; ring
    rw [hid]
    calc
      _ ≤ |inner ℝ v (A v)| + |inner ℝ (u-v) (A u)| + |inner ℝ v (A (u-v))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith [hbound v hv]
  have hr (x : E) : |A.rayleighQuotient x| ≤ t + ‖A‖/2 := by
    by_cases hx : x = 0
    · simp only [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      positivity
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u := ‖x‖⁻¹ • x
      have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
      have he := A.rayleigh_smul x (inv_ne_zero hn.ne')
      have hur : A.rayleighQuotient u = inner ℝ u (A u) := by
        simp only [ContinuousLinearMap.rayleighQuotient,
          ContinuousLinearMap.reApplyInnerSelf_apply, hu1, one_pow, div_one,
          RCLike.re_to_real, real_inner_comm]
      rw [← he, hur]
      exact hu u hu1
  have hn : ‖A‖ ≤ t + ‖A‖/2 := by
    calc
      ‖A‖ = ⨆ x, |A.rayleighQuotient x| := A.norm_eq_iSup_rayleighQuotient hA
      _ ≤ _ := ciSup_le hr
  linarith

/-- If [the sample contains at least one vector](hyp:hn) and [u is a unit vector](hyp:hu),
then [the quadratic form along u of the empirical Gram operator minus identity equals the sample average
of the squared projections onto u minus one](goal). -/
lemma blpEmpiricalGram_quadratic_centered {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) (Z : Fin n → E)
    (u : E) (hu : ‖u‖ = 1) :
    inner ℝ u ((blpEmpiricalGram Z - ContinuousLinearMap.id ℝ E) u) =
      (n : ℝ)⁻¹ * ∑ i, ((inner ℝ u (Z i))^2 - 1) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    blpEmpiricalGram_apply, inner_sub_right, real_inner_smul_right, inner_sum,
    real_inner_self_eq_norm_sq, hu, one_pow, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [real_inner_comm (Z _) u, ← pow_two]
  field_simp


/-- [There is a positive universal constant C such that, for measurable features satisfying isotropy,
the sub-Gaussian bound K2 and the characterization of directional sub-Gaussian norms as the infimum of positive scales
with squared-exponential moment at most two, every positive τ and nonempty independent sample satisfy this bound:
the probability that the whitened empirical Gram operator differs from identity in operator norm by more than
2CK2²(√(τ/n) + τ/n) is at most 9ᵏ times 2 exp(−τ)](goal). -/
lemma blp_gram_deviation_probability : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (k : ℕ) (eta : X → Euclid k) (K2 : ℝ),
      Measurable eta → assumption_eta_tails_isotropy PX eta →
      assumption_eta_tails_subgaussian PX eta K2 → assumption_pin_16 PX eta →
    ∀ (tau : ℝ), 0 < tau → ∀ n : ℕ, 1 ≤ n →
      sampleLaw PX n {s | 2*(C*K2^2*(Real.sqrt (tau/n)+tau/n)) <
        ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i)) -
          ContinuousLinearMap.id ℝ (Euclid k)‖} ≤
        (9 : ℝ≥0∞)^k * ENNReal.ofReal (2*Real.exp (-tau)) := by
  classical
  obtain ⟨C, hC, hbernstein⟩ := lr_blp_bernstein
  refine ⟨C, hC, ?_⟩
  intro X _ PX _ k eta K2 heta hiso htail hpin tau htau n hn
  obtain ⟨net, hunit, hcover, hcard⟩ :=
    Causalean.Mathlib.Analysis.NormedSpace.exists_internal_net_card_le
      (Euclid k) {u | ‖u‖ = 1} (fun _ h => h.le) (by norm_num : (0 : ℝ) < 1/4)
  let mu := sampleLaw PX n
  let : IsProbabilityMeasure mu :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => PX)))
  let t := C*K2^2*(Real.sqrt (tau/n)+tau/n)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let G := fun s : Fin n → X =>
    blpEmpiricalGram (fun i => whitenedFeature PX eta (s i)) -
      ContinuousLinearMap.id ℝ (Euclid k)
  have hbad (u : Euclid k) (hu : ‖u‖ = 1) :
      mu {s | t < |inner ℝ u (G s u)|} ≤ ENNReal.ofReal (2*Real.exp (-tau)) := by
    let E : Set (Fin n → X) := {s | |(n : ℝ)⁻¹ *
      ∑ i, ((inner ℝ u (whitenedFeature PX eta (s i)))^2 - 1)| ≤ t}
    have hE : MeasurableSet E := by
      dsimp [E]
      unfold whitenedFeature
      apply measurableSet_le _ measurable_const
      fun_prop
    have hprob := hbernstein X PX k eta K2 heta hiso htail hpin u tau hu htau n hn
    change ENNReal.ofReal (1-2*Real.exp (-tau)) ≤ mu E at hprob
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one] at hprob
    have hsum : mu E + mu Eᶜ ≤ mu E + ENNReal.ofReal (2*Real.exp (-tau)) := by
      rw [measure_add_measure_compl hE, measure_univ]
      simpa only [add_comm] using (tsub_le_iff_right.mp hprob)
    have hcomp : mu Eᶜ ≤ ENNReal.ofReal (2*Real.exp (-tau)) :=
      (ENNReal.add_le_add_iff_left (measure_ne_top mu E)).mp hsum
    apply le_trans (measure_mono ?_) hcomp
    intro s hs
    change ¬ _ ≤ t
    change t < |inner ℝ u ((blpEmpiricalGram (fun i => whitenedFeature PX eta (s i)) -
      ContinuousLinearMap.id ℝ (Euclid k)) u)| at hs
    rw [blpEmpiricalGram_quadratic_centered hn _ u hu] at hs
    exact not_le.mpr hs
  have hsubset : {s | 2*t < ‖G s‖} ⊆
      ⋃ u ∈ net, {s | t < |inner ℝ u (G s u)|} := by
    intro s hs
    by_contra h
    have hbound : ∀ u ∈ net, |inner ℝ u (G s u)| ≤ t := by
      intro u hu
      by_contra hlt
      exact h (Set.mem_iUnion_of_mem u (Set.mem_iUnion_of_mem hu (lt_of_not_ge hlt)))
    have hsym : (G s).IsSymmetric :=
      (blpEmpiricalGram_symmetric _).sub (by intro u v; rfl)
    exact (not_lt_of_ge (blp_quarter_net_norm (G s) hsym net hunit hcover t ht hbound)) hs
  have hcardE : (net.card : ℝ≥0∞) ≤ (9 : ℝ≥0∞)^k := by
    have hc : (net.card : ℝ) ≤ (9 : ℝ)^k := by norm_num at hcard ⊢; exact hcard
    have he := ENNReal.ofReal_le_ofReal hc
    simpa using he
  change mu {s | 2*t < ‖G s‖} ≤ _
  calc
    _ ≤ mu (⋃ u ∈ net, {s | t < |inner ℝ u (G s u)|}) := measure_mono hsubset
    _ ≤ ∑ u ∈ net, mu {s | t < |inner ℝ u (G s u)|} := measure_biUnion_finset_le net _
    _ ≤ ∑ _u ∈ net, ENNReal.ofReal (2*Real.exp (-tau)) :=
      Finset.sum_le_sum (fun u hu => hbad u (hunit u hu))
    _ = (net.card : ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-tau)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardE zero_le


/-- [There is a positive constant C depending only on K2 such that, for measurable features satisfying isotropy,
the sub-Gaussian bound K2 and the characterization of directional sub-Gaussian norms as the infimum of positive scales
with squared-exponential moment at most two, and any δ strictly between zero and one,
a sample size of at least C(k + log(4/δ)) makes the probability that the whitened empirical Gram operator
differs from identity in operator norm by more than one half at most δ/2](goal). -/
lemma blp_gram_half_probability (K2 : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (k : ℕ) (eta : X → Euclid k),
      Measurable eta → assumption_eta_tails_isotropy PX eta →
      assumption_eta_tails_subgaussian PX eta K2 → assumption_pin_16 PX eta →
    ∀ delta : ℝ, 0 < delta → delta < 1 → ∀ n : ℕ,
      C*(k+Real.log (4/delta)) ≤ n →
      sampleLaw PX n {s | (1/2 : ℝ) <
        ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i)) -
          ContinuousLinearMap.id ℝ (Euclid k)‖} ≤ ENNReal.ofReal (delta/2) := by
  obtain ⟨B, hB, htail⟩ := blp_gram_deviation_probability
  let t := B*K2^2
  let M := max 1 (8*t)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMt : 8*t ≤ M := le_max_right _ _
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨8*M^2, by positivity, ?_⟩
  intro X _ PX _ k eta heta hiso hsub hpin delta hd hd1 n hn
  let tau := (k : ℝ)*Real.log 9 + Real.log (4/delta)
  let base := (k : ℝ)+Real.log (4/delta)
  have hlog : 0 < Real.log (4/delta) := Real.log_pos (by
    apply (lt_div_iff₀ hd).mpr
    linarith)
  have hbase : 0 < base := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hlog
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have htau : 0 < tau := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg k) hlog9.le) hlog
  have hlog9up : Real.log 9 ≤ 8 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have htauup : tau ≤ 8*base := by dsimp [tau, base]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hnR : 0 < (n : ℝ) := (mul_pos (by positivity : 0 < 8*M^2) hbase).trans_le hn
  have hnN : 1 ≤ n := by exact_mod_cast (Nat.cast_pos.mp hnR)
  have hbudget : tau*M^2 ≤ (n : ℝ) := by
    calc
      _ ≤ (8*base)*M^2 := mul_le_mul_of_nonneg_right htauup (sq_nonneg _)
      _ = (8*M^2)*base := by ring
      _ ≤ _ := hn
  have hq : tau/(n : ℝ) ≤ (1/M)^2 := by
    apply (div_le_iff₀ hnR).mpr
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    simpa only [div_mul_eq_mul_div, mul_comm] using hbudget
  have hsqrt : Real.sqrt (tau/(n : ℝ)) ≤ 1/M := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hq⟩
  have hlinear : tau/(n : ℝ) ≤ 1/M := by
    have hm : 1/M ≤ 1 := (div_le_one hM).mpr hM1
    have hm0 : 0 ≤ 1/M := by positivity
    exact hq.trans (by nlinarith)
  have hthreshold : 2*(B*K2^2*(Real.sqrt (tau/n)+tau/n)) ≤ (1/2 : ℝ) := by
    calc
      _ ≤ 2*(t*(1/M+1/M)) := by
        change 2*(t*_) ≤ _
        gcongr
      _ = (4*t)/M := by ring
      _ ≤ _ := (div_le_iff₀ hM).mpr (by linarith)
  have hprob := htail X PX k eta K2 heta hiso hsub hpin tau htau n hnN
  apply le_trans (measure_mono (fun s hs => lt_of_le_of_lt hthreshold hs))
    (hprob.trans ?_)
  have heq : (9 : ℝ)^k * (2*Real.exp (-tau)) = delta/2 := by
    have hexp : Real.exp tau = (9 : ℝ)^k * (4/delta) := by
      dsimp [tau]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9),
        Real.exp_log (by positivity : 0 < 4/delta)]
    rw [Real.exp_neg, hexp]
    field_simp
    ring
  calc
    _ = ENNReal.ofReal ((9 : ℝ)^k * (2*Real.exp (-tau))) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      simp
    _ = _ := by rw [heq]
  exact le_rfl

/-- If [G differs from identity in operator norm by at most one half](hyp:hG), then
[its quadratic form at any v is at least one half of the squared norm of v](goal). -/
lemma blp_gram_coercive_of_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E →L[ℝ] E)
    (hG : ‖G - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) (v : E) :
    (1/2 : ℝ)*‖v‖^2 ≤ inner ℝ v (G v) := by
  have hi := abs_real_inner_le_norm v ((G - ContinuousLinearMap.id ℝ E) v)
  have hop := (G - ContinuousLinearMap.id ℝ E).le_opNorm v
  have he : inner ℝ v ((G - ContinuousLinearMap.id ℝ E) v) =
      inner ℝ v (G v) - ‖v‖^2 := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      real_inner_self_eq_norm_sq]
  have hbound : |inner ℝ v ((G - ContinuousLinearMap.id ℝ E) v)| ≤
      (1/2 : ℝ)*‖v‖^2 := by
    calc
      _ ≤ ‖v‖*‖(G - ContinuousLinearMap.id ℝ E) v‖ := hi
      _ ≤ ‖v‖*((1/2 : ℝ)*‖v‖) :=
        mul_le_mul_of_nonneg_left
          (hop.trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  rw [he] at hbound
  linarith [neg_abs_le (inner ℝ v (G v) - ‖v‖^2)]


/-- If [v globally minimizes the sample least-squares loss](hyp:hmin), then
[the empirical Gram operator applied to v equals the sample average of each score times its feature vector](goal). -/
lemma blp_leastSquares_normal_equation {X : Type*} [MeasurableSpace X]
    {k n : ℕ} (eta : X → Euclid k) (scores : Sample X n → Fin n → ℝ)
    (s : Sample X n) (v : Euclid k)
    (hmin : ∀ beta, leastSquaresLoss eta scores s v ≤ leastSquaresLoss eta scores s beta) :
    blpEmpiricalGram (fun i => eta (s i).1) v =
      (n : ℝ)⁻¹ • ∑ i, scores s i • eta (s i).1 := by
  classical
  have hnormal := Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsq_normal_equations
    (Φ := fun i j => eta (s i).1 j) (w := fun _ => (1 : ℝ))
    (Y := scores s) (c := fun j => v j) (fun _ => by norm_num) (by
      intro beta
      simpa only [Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsqObjective,
        Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsqResidual,
        leastSquaresLoss, one_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, mul_comm] using hmin (WithLp.toLp 2 beta))
  rw [blpEmpiricalGram_apply]
  apply congrArg (fun z : Euclid k => (n : ℝ)⁻¹ • z)
  apply PiLp.ext
  intro j
  have hj := hnormal j
  have hi (i : Fin n) : (∑ l, v l * eta (s i).1 l) = inner ℝ (eta (s i).1) v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Causalean.Mathlib.LinearAlgebra.NormalEquations.lstsqResidual,
    one_mul, hi, sub_mul, Finset.sum_sub_distrib] at hj
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    using (sub_eq_zero.mp hj).symm

/-- If [v globally minimizes the sample least-squares loss](hyp:hmin) and
[the empirical Gram operator differs from identity in operator norm by at most one half](hyp:hgram),
then [the distance from v to any reference coefficient v0 is at most twice the norm of the sample average
of the residual relative to v0 times its feature vector](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma blp_leastSquares_error_of_gram {X : Type*} [MeasurableSpace X]
    {k n : ℕ} (eta : X → Euclid k) (scores : Sample X n → Fin n → ℝ)
    (s : Sample X n) (v v0 : Euclid k)
    (hmin : ∀ beta, leastSquaresLoss eta scores s v ≤ leastSquaresLoss eta scores s beta)
    (hgram : ‖blpEmpiricalGram (fun i => eta (s i).1) -
      ContinuousLinearMap.id ℝ (Euclid k)‖ ≤ (1 / 2 : ℝ)) :
    ‖v-v0‖ ≤ 2*‖(n : ℝ)⁻¹ • ∑ i,
      (scores s i - inner ℝ v0 (eta (s i).1)) • eta (s i).1‖ := by
  let G := blpEmpiricalGram (fun i => eta (s i).1)
  let z := (n : ℝ)⁻¹ • ∑ i,
    (scores s i - inner ℝ v0 (eta (s i).1)) • eta (s i).1
  have hnormal : G (v-v0) = z := by
    rw [map_sub, blp_leastSquares_normal_equation eta scores s v hmin,
      blpEmpiricalGram_apply]
    simp only [z, sub_smul, Finset.sum_sub_distrib, smul_sub, real_inner_comm]
  have hcoerce := blp_gram_coercive_of_norm G hgram (v-v0)
  rw [hnormal] at hcoerce
  have hi := (le_abs_self (inner ℝ (v-v0) z)).trans (abs_real_inner_le_norm (v-v0) z)
  change ‖v-v0‖ ≤ 2*‖z‖
  by_cases he : ‖v-v0‖ = 0
  · rw [he]
    positivity
  · have hep : 0 < ‖v-v0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
    apply (mul_le_mul_iff_right₀ hep).mp
    nlinarith


/-- If [each sample vector is measurable](hyp:hZ), then [the empirical Gram operator is measurable as a function of the underlying random input](goal). -/
@[fun_prop] lemma blpEmpiricalGram_measurable {Omega : Type*} [MeasurableSpace Omega]
    {k n : ℕ} (Z : Fin n → Omega → Euclid k) (hZ : ∀ i, Measurable (Z i)) :
    Measurable (fun w => blpEmpiricalGram (fun i => Z i w)) := by
  have hc : Continuous (fun z : Euclid k => (innerSL ℝ z).smulRight z) :=
    ((ContinuousLinearMap.smulRightL ℝ (Euclid k) (Euclid k)).continuous.comp
      (innerSL ℝ).continuous).clm_apply continuous_id
  have hi (i : Fin n) : Measurable (fun w => (innerSL ℝ (Z i w)).smulRight (Z i w)) :=
    hc.measurable.comp (hZ i)
  unfold blpEmpiricalGram
  fun_prop

/-- [There is a positive constant C depending only on K2 such that, for an observation law with covariate marginal PX
and measurable features satisfying isotropy, the sub-Gaussian bound K2 and the characterization of directional sub-Gaussian norms
as the infimum of positive scales with squared-exponential moment at most two under PX,
every δ strictly between zero and one and sample size at least C(k + log(4/δ)) give probability at most δ/2
that the observed whitened empirical Gram operator differs from identity in operator norm by more than one half](goal). -/
lemma blp_observed_gram_half_probability (K2 : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
      (Q : Measure (Observation X)) [IsProbabilityMeasure Q]
      (k : ℕ) (eta : X → Euclid k),
      Q.map Prod.fst = PX → Measurable eta → assumption_eta_tails_isotropy PX eta →
      assumption_eta_tails_subgaussian PX eta K2 → assumption_pin_16 PX eta →
    ∀ delta : ℝ, 0 < delta → delta < 1 → ∀ n : ℕ,
      C*(k+Real.log (4/delta)) ≤ n →
      sampleLaw Q n {s | (1/2 : ℝ) <
        ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i).1) -
          ContinuousLinearMap.id ℝ (Euclid k)‖} ≤ ENNReal.ofReal (delta/2) := by
  obtain ⟨C, hC, h⟩ := blp_gram_half_probability K2
  refine ⟨C, hC, ?_⟩
  intro X _ PX _ Q _ k eta hlaw heta hiso htail hpin delta hd hd1 n hn
  have hmap : (sampleLaw Q n).map (fun s i => (s i).1) = sampleLaw PX n := by
    unfold sampleLaw
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    simp_rw [hlaw]
  let E : Set (Fin n → X) := {s | (1/2 : ℝ) <
    ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i)) -
      ContinuousLinearMap.id ℝ (Euclid k)‖}
  have hE : MeasurableSet E := by
    apply measurableSet_lt measurable_const
    have hw (i : Fin n) : Measurable (fun s : Fin n → X => whitenedFeature PX eta (s i)) := by
      unfold whitenedFeature
      fun_prop
    fun_prop
  have heq : sampleLaw Q n {s | (1/2 : ℝ) <
      ‖blpEmpiricalGram (fun i => whitenedFeature PX eta (s i).1) -
        ContinuousLinearMap.id ℝ (Euclid k)‖} = sampleLaw PX n E := by
    rw [← hmap, Measure.map_apply (by fun_prop) hE]
    rfl
  rw [heq]
  exact h X PX k eta heta hiso htail hpin delta hd hd1 n hn

end
end Papers.CateLrNov22.Prior
