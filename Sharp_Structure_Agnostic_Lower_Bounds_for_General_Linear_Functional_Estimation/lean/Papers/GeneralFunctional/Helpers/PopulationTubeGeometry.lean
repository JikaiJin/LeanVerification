module
public import Papers.GeneralFunctional.Helpers.PopulationLawTube
public import Papers.GeneralFunctional.AlignmentV2SupportComponents

/-! Quantitative density budgets for the fixed local testing cap. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace Papers.GeneralFunctional.PopulationModelRestriction

/-- For [a reference, base and two raw directions](hyp:μ,p,g,h),
[common essential bounds](hyp:hg,hh) by [a nonnegative budget](hyp:B,hB)
give [the two-parameter density-distance estimate](goal) at [the two signed times](hyp:s,t). -/
lemma two_parameter_distance_budget {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p g h : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : eLpNorm g ⊤ μ ≤ ENNReal.ofReal B)
    (hh : eLpNorm h ⊤ μ ≤ ENNReal.ofReal B) (s t : ℝ) :
    densityDistance μ (Definitions.twoParameterDensity p g h s t) p ≤
      ENNReal.ofReal ((|s| + |t|) * B) := by
  have hga := BumpReferenceComponents.essential_bound_to_reference μ μ
    (Measure.AbsolutelyContinuous.refl μ) g B hB hg
  have hha := BumpReferenceComponents.essential_bound_to_reference μ μ
    (Measure.AbsolutelyContinuous.refl μ) h B hB hh
  have hdiff : ∀ᵐ x ∂μ,
      ‖Definitions.twoParameterDensity p g h s t x - p x‖ ≤ (|s| + |t|) * B := by
    filter_upwards [hga,hha] with x hx hy
    rw [Real.norm_eq_abs] at hx hy
    have heq : Definitions.twoParameterDensity p g h s t x - p x = s * g x + t * h x := by
      simp only [Definitions.twoParameterDensity]
      ring
    rw [heq,Real.norm_eq_abs]
    calc
      |s * g x + t * h x| ≤ |s * g x| + |t * h x| := by simpa only [Real.norm_eq_abs] using norm_add_le (s * g x) (t * h x)
      _ = |s| * |g x| + |t| * |h x| := by rw [abs_mul,abs_mul]
      _ ≤ |s| * B + |t| * B := add_le_add
        (mul_le_mul_of_nonneg_left hx (abs_nonneg s))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg t))
      _ = (|s| + |t|) * B := by ring
  exact eLpNormEssSup_le_of_ae_bound hdiff

/-- [One positive cap](goal), determined by [the fixed positive source cap and neighborhood width](hyp:a,η,ha,hη)
and [a nonnegative direction budget](hyp:B,hB), controls every pair of signed times inside it.
The cap is chosen before any tolerance sequence or signs. -/
lemma positive_two_parameter_time (a η B : ℝ) (ha : 0 < a) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ a ∧
      ∀ s t : ℝ, |s| ≤ τ → |t| ≤ τ → (|s| + |t|) * B ≤ η := by
  let τ := min a (η / (2 * (B + 1)))
  have hd : 0 < 2 * (B + 1) := by positivity
  have hτ : 0 < τ := lt_min ha (div_pos hη hd)
  have hbudget : τ * (2 * (B + 1)) ≤ η :=
    (le_div_iff₀ hd).mp (min_le_right a _)
  refine ⟨τ,hτ,min_le_left _ _,?_⟩
  intro s t hs ht
  have hstep : (|s| + |t|) * B ≤ (τ + τ) * B :=
    mul_le_mul_of_nonneg_right (add_le_add hs ht) hB
  nlinarith

/-- For [joint and marginal references and actual anchor laws](hyp:μ,ν,P₀,Q₀),
[valid anchor densities](hyp:p₀,q₀,hp₀,hq₀) with [a positive common floor](hyp:b₀,hb₀,hpLower,hqLower),
[measurable integrable directions](hyp:d,e,hdgm,hdgi,hdkm,hdki,hegm,hegi,hekm,heki)
obey [one common essential bound](hyp:B,hB,hdg,hdk,heg,hek).
If [the signed times fit the nonnegative neighborhood budget](hyp:s,t,η,hη,hsmall,hbudget)
and [the actual endpoint laws realize the signed affine sums](hyp:P,Q,hP,hQ),
[those endpoint laws belong to the density neighborhood](goal). -/
lemma lawTube_of_two_parameter_signed {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (ν : Measure Z)
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (p₀ : Z × W → ℝ) (q₀ : Z → ℝ)
    (hp₀ : RepresentsDensity μ P₀ p₀) (hq₀ : RepresentsDensity ν Q₀ q₀)
    (b₀ B η : ℝ) (hb₀ : 0 < b₀) (hB : 0 ≤ B) (hη : 0 ≤ η) (hsmall : η ≤ b₀ / 2)
    (hpLower : ∀ᵐ o ∂μ, b₀ ≤ p₀ o) (hqLower : ∀ᵐ z ∂ν, b₀ ≤ q₀ z)
    (d e : RawDirection Z W)
    (hdgm : Measurable d.1) (hdgi : Integrable d.1 μ)
    (hdkm : Measurable d.2) (hdki : Integrable d.2 ν)
    (hegm : Measurable e.1) (hegi : Integrable e.1 μ)
    (hekm : Measurable e.2) (heki : Integrable e.2 ν)
    (hdg : eLpNorm d.1 ⊤ μ ≤ ENNReal.ofReal B)
    (hdk : eLpNorm d.2 ⊤ ν ≤ ENNReal.ofReal B)
    (heg : eLpNorm e.1 ⊤ μ ≤ ENNReal.ofReal B)
    (hek : eLpNorm e.2 ⊤ ν ≤ ENNReal.ofReal B)
    (s t : ℝ) (hbudget : (|s| + |t|) * B ≤ η)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (hP : (P : Measure (Z × W)).toSignedMeasure = (P₀ : Measure _).toSignedMeasure +
      s • μ.withDensityᵥ d.1 + t • μ.withDensityᵥ e.1)
    (hQ : (Q : Measure Z).toSignedMeasure = (Q₀ : Measure _).toSignedMeasure +
      s • ν.withDensityᵥ d.2 + t • ν.withDensityᵥ e.2) :
    (P,Q) ∈ LawTube μ ν p₀ q₀ η := by
  have hDP := (two_parameter_distance_budget μ p₀ d.1 e.1 B hB hdg heg s t).trans
    (ENNReal.ofReal_le_ofReal hbudget)
  have hDQ := (two_parameter_distance_budget ν q₀ d.2 e.2 B hB hdk hek s t).trans
    (ENNReal.ofReal_le_ofReal hbudget)
  have hPosP : 0 ≤ᵐ[μ] Definitions.twoParameterDensity p₀ d.1 e.1 s t :=
    (density_floor_of_distance μ _ p₀ b₀ η hη hsmall hpLower hDP).mono
      (fun _ h => (half_pos hb₀).le.trans h)
  have hPosQ : 0 ≤ᵐ[ν] Definitions.twoParameterDensity q₀ d.2 e.2 s t :=
    (density_floor_of_distance ν _ q₀ b₀ η hη hsmall hqLower hDQ).mono
      (fun _ h => (half_pos hb₀).le.trans h)
  refine ⟨Definitions.twoParameterDensity p₀ d.1 e.1 s t,
    Definitions.twoParameterDensity q₀ d.2 e.2 s t,?_,?_,hDP,hDQ⟩
  · exact SourcePeanoFollowup.twoParameterDensity_represents μ P₀ P p₀ d.1 e.1 hp₀
      hdgm hdgi hegm hegi s t hPosP hP
  · exact SourcePeanoFollowup.twoParameterDensity_represents ν Q₀ Q q₀ d.2 e.2 hq₀
      hdkm hdki hekm heki s t hPosQ hQ

/-- For [a finite fixed direction family](hyp:d,hFinite) and [the source direction norms](hyp:μ,ν,normG,normK,hG,hK),
[one positive real bound controls both density components and the real direction sizes for every family member](goal).
This bound depends only on the fixed directions and precedes every tolerance sequence. -/
lemma finite_family_direction_budget {Z W ι : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [Fintype ι]
    (μ : Measure (Z × W)) (ν : Measure Z)
    (normG : SignedMeasure (Z × W) → ℝ≥0∞) (normK : SignedMeasure Z → ℝ≥0∞)
    (hG : IsDirectionNorm μ normG) (hK : IsDirectionNorm ν normK)
    (d : ι → RawDirection Z W)
    (hFinite : ∀ i, FiniteRawDirection μ ν normG normK (d i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ i,
      eLpNorm (d i).1 ⊤ μ ≤ ENNReal.ofReal B ∧
      eLpNorm (d i).2 ⊤ ν ≤ ENNReal.ofReal B ∧
      (normG (μ.withDensityᵥ (d i).1) + normK (ν.withDensityᵥ (d i).2)).toReal ≤ B := by
  classical
  let size : ι → ℝ := fun i =>
    (normG (μ.withDensityᵥ (d i).1) + normK (ν.withDensityᵥ (d i).2)).toReal
  let B : ℝ := 1 + ∑ i, size i
  have hn (i : ι) : 0 ≤ size i := ENNReal.toReal_nonneg
  have hsum : 0 ≤ ∑ i, size i := Finset.sum_nonneg (fun i _ => hn i)
  have hB : 0 < B := by dsimp [B]; linarith
  have hle (i : ι) : size i ≤ ∑ j, size j :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  refine ⟨B,hB,?_⟩
  intro i
  have hi := ParametricPathComponents.finite_norm_density_bound μ ν normG normK hG hK (d i) (hFinite i)
  have hlarge : size i + 1 ≤ B := by dsimp [B]; linarith [hle i]
  refine ⟨hi.2.1.trans (ENNReal.ofReal_le_ofReal hlarge),
    hi.2.2.trans (ENNReal.ofReal_le_ofReal hlarge),?_⟩
  change size i ≤ B
  linarith

end Papers.GeneralFunctional.PopulationModelRestriction
