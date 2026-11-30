module
public import Papers.GeneralFunctional.BumpApproximationComponents
public import Papers.GeneralFunctional.BumpFiniteModulationComponents
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.BumpReferenceComponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpOperatorComponents
open BumpApproximationComponents.Uniform

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), [a base L2 class](hyp:base), and [a bounded measurable multiplier class under counting measure](hyp:u), [the projected multiplier times the base representative belongs to L2 under the reference](goal). Counting measure makes the multiplier bound valid at every projected point. -/
lemma multiplier_memLp {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) (u : CountingLinf X) :
    MemLp (fun o => (u : X → ℝ) (projection o) * (base : Ω → ℝ) o) 2 μ := by
  apply (Lp.memLp base).of_le_mul (c := ‖u‖)
    (((Lp.stronglyMeasurable u).measurable.comp hProjection).aestronglyMeasurable.mul
      (Lp.memLp base).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun o => by
    change ‖(u : X → ℝ) (projection o) * (base : Ω → ℝ) o‖ ≤ ‖u‖ * ‖(base : Ω → ℝ) o‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (counting_pointwise_bound u (projection o)) (norm_nonneg _)

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), [a base L2 class](hyp:base), and [a bounded counting-measure multiplier](hyp:u), [the multiplied L2 class](goal) is represented by the base function times the multiplier evaluated at the projection. -/
noncomputable def multiplierL2 {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) (u : CountingLinf X) : Lp ℝ 2 μ :=
  (multiplier_memLp μ projection hProjection base u).toLp
    (fun o => (u : X → ℝ) (projection o) * (base : Ω → ℝ) o)

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), [a base L2 class](hyp:base), and [a bounded counting-measure multiplier](hyp:u), [the selected function of the multiplied class agrees almost everywhere with the projected pointwise product](goal). The equality is under the reference measure on the base space. -/
lemma multiplierL2_coe {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) (u : CountingLinf X) :
    (multiplierL2 μ projection hProjection base u : Ω → ℝ) =ᵐ[μ]
      (fun o => (u : X → ℝ) (projection o) * (base : Ω → ℝ) o) :=
  MemLp.coeFn_toLp _

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), [a base L2 class](hyp:base), and [a bounded counting-measure multiplier](hyp:u), [the product class norm is at most the multiplier supremum norm times the base L2 norm](goal). -/
lemma multiplierL2_norm_le {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) (u : CountingLinf X) :
    ‖multiplierL2 μ projection hProjection base u‖ ≤ ‖u‖ * ‖base‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplierL2_coe μ projection hProjection base u] with o ho
  rw [ho,norm_mul]
  exact mul_le_mul_of_nonneg_right (counting_pointwise_bound u (projection o)) (norm_nonneg _)

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), [a base L2 class](hyp:base), and [two bounded counting-measure multipliers](hyp:u,v), [multiplication of the base class respects addition of the multipliers](goal), as an equality of L2 classes. -/
lemma multiplierL2_add {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) (u v : CountingLinf X) :
    multiplierL2 μ projection hProjection base (u+v) =
      multiplierL2 μ projection hProjection base u + multiplierL2 μ projection hProjection base v := by
  apply Lp.ext
  filter_upwards [multiplierL2_coe μ projection hProjection base (u+v),
    multiplierL2_coe μ projection hProjection base u,multiplierL2_coe μ projection hProjection base v,
    Lp.coeFn_add (multiplierL2 μ projection hProjection base u) (multiplierL2 μ projection hProjection base v)] with o huv hu hv hAdd
  rw [huv,hAdd]
  change ((u+v : CountingLinf X) : X → ℝ) (projection o) * (base : Ω → ℝ) o =
    (multiplierL2 μ projection hProjection base u : Ω → ℝ) o +
      (multiplierL2 μ projection hProjection base v : Ω → ℝ) o
  rw [hu,hv,Measure.ae_count_iff.mp (Lp.coeFn_add u v) (projection o)]
  exact add_mul _ _ _

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), [a base L2 class](hyp:base), [a real scalar](hyp:c), and [a bounded counting-measure multiplier](hyp:u), [multiplication of the base class respects real scaling of the multiplier](goal). -/
lemma multiplierL2_smul {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) (c : ℝ) (u : CountingLinf X) :
    multiplierL2 μ projection hProjection base (c • u) = c • multiplierL2 μ projection hProjection base u := by
  apply Lp.ext
  filter_upwards [multiplierL2_coe μ projection hProjection base (c • u),
    multiplierL2_coe μ projection hProjection base u,
    Lp.coeFn_smul c (multiplierL2 μ projection hProjection base u)] with o hcu hu hSmul
  rw [hcu,hSmul]
  change ((c • u : CountingLinf X) : X → ℝ) (projection o) * (base : Ω → ℝ) o =
    c * (multiplierL2 μ projection hProjection base u : Ω → ℝ) o
  rw [hu,Measure.ae_count_iff.mp (Lp.coeFn_smul c u) (projection o)]
  exact mul_assoc _ _ _

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), and [a base L2 class](hyp:base), [projected multiplication by that fixed base defines a real linear map from bounded counting-measure multipliers to L2](goal). -/
noncomputable def multiplierLinear {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) : CountingLinf X →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := multiplierL2 μ projection hProjection base
  map_add' := multiplierL2_add μ projection hProjection base
  map_smul' := multiplierL2_smul μ projection hProjection base

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), and [a base L2 class](hyp:base), [projected multiplication defines a continuous real linear map into L2](goal). Its continuity construction uses the base L2 norm as the multiplier-norm bound. -/
noncomputable def multiplierCLM {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (base : Lp ℝ 2 μ) : CountingLinf X →L[ℝ] Lp ℝ 2 μ :=
  (multiplierLinear μ projection hProjection base).mkContinuous ‖base‖
    (fun u => (multiplierL2_norm_le μ projection hProjection base u).trans_eq (mul_comm _ _))

/-- For [a raw paired direction](hyp:d) and [two bounded counting-measure multiplier classes](hyp:u,v), [modulating by their sum is the literal sum of the separately modulated raw directions](goal). Counting-measure class identities hold at every coordinate point. -/
lemma modulate_counting_add {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁]
    (d : RawDirection (Z₁ × Z₂) W) (u v : CountingLinf Z₁) :
    modulateRaw ((u+v : CountingLinf Z₁) : Z₁ → ℝ) d =
      modulateRaw (u : Z₁ → ℝ) d + modulateRaw (v : Z₁ → ℝ) d := by
  apply Prod.ext
  · funext o
    change ((u+v : CountingLinf Z₁) : Z₁ → ℝ) o.1.1*d.1 o =
      (u : Z₁ → ℝ) o.1.1*d.1 o + (v : Z₁ → ℝ) o.1.1*d.1 o
    rw [Measure.ae_count_iff.mp (Lp.coeFn_add u v) o.1.1]
    exact add_mul _ _ _
  · funext z
    change ((u+v : CountingLinf Z₁) : Z₁ → ℝ) z.1*d.2 z =
      (u : Z₁ → ℝ) z.1*d.2 z + (v : Z₁ → ℝ) z.1*d.2 z
    rw [Measure.ae_count_iff.mp (Lp.coeFn_add u v) z.1]
    exact add_mul _ _ _

/-- For [a raw paired direction](hyp:d), [a real scalar](hyp:c), and [a bounded counting-measure multiplier](hyp:u), [modulating by the scaled multiplier is the real scalar multiple of the original modulated raw direction](goal). The equality is between the raw function pairs. -/
lemma modulate_counting_smul {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁]
    (d : RawDirection (Z₁ × Z₂) W) (c : ℝ) (u : CountingLinf Z₁) :
    modulateRaw ((c • u : CountingLinf Z₁) : Z₁ → ℝ) d = c • modulateRaw (u : Z₁ → ℝ) d := by
  apply Prod.ext
  · funext o
    change ((c • u : CountingLinf Z₁) : Z₁ → ℝ) o.1.1*d.1 o = c*((u : Z₁ → ℝ) o.1.1*d.1 o)
    rw [Measure.ae_count_iff.mp (Lp.coeFn_smul c u) o.1.1]
    exact mul_assoc _ _ _
  · funext z
    change ((c • u : CountingLinf Z₁) : Z₁ → ℝ) z.1*d.2 z = c*((u : Z₁ → ℝ) z.1*d.2 z)
    rw [Measure.ae_count_iff.mp (Lp.coeFn_smul c u) z.1]
    exact mul_assoc _ _ _

/-- For [a continuous real linear constraint map](hyp:F), [a covariate reference](hyp:μ), [a raw nuisance map](hyp:η), [base densities](hyp:p,q), and [a raw direction](hyp:d), let [S be the admitted direction set](hyp:S). If [every multiplier in the constraint kernel gives an admitted modulated direction](hyp:hDomain) and [the statistical first derivative is linear on that domain](hyp:hLinear), [these modulated derivative classes define a real linear map from the constraint kernel to L2](goal). -/
noncomputable def derivativeLinear {Z₁ Z₂ W G : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : CountingLinf Z₁ →L[ℝ] G) (μ : Measure (Z₁ × Z₂))
    (η : (((Z₁ × Z₂) × W) → ℝ) → (Z₁ × Z₂ → ℝ) → Z₁ × Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (hDomain : ∀ u : LinearMap.ker F.toLinearMap, modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d ∈ S)
    (hLinear : LinearOnDomain S (nuisanceFirst μ η p q)) :
    LinearMap.ker F.toLinearMap →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := fun u => nuisanceFirst μ η p q (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d)
  map_add' := by
    intro u v
    have hEq : modulateRaw (((u+v : LinearMap.ker F.toLinearMap) : CountingLinf Z₁) : Z₁ → ℝ) d =
        modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d + modulateRaw ((v : CountingLinf Z₁) : Z₁ → ℝ) d :=
      modulate_counting_add d (u : CountingLinf Z₁) (v : CountingLinf Z₁)
    change nuisanceFirst μ η p q _ = nuisanceFirst μ η p q _ + nuisanceFirst μ η p q _
    rw [hEq]
    exact hLinear.1 _ (hDomain u) _ (hDomain v) (hEq ▸ hDomain (u+v))
  map_smul' := by
    intro c u
    have hEq : modulateRaw (((c • u : LinearMap.ker F.toLinearMap) : CountingLinf Z₁) : Z₁ → ℝ) d =
        c • modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d :=
      modulate_counting_smul d c (u : CountingLinf Z₁)
    change nuisanceFirst μ η p q _ = c • nuisanceFirst μ η p q _
    rw [hEq]
    exact hLinear.2 c _ (hDomain u) (hEq ▸ hDomain (c • u))

/-- For [a continuous real linear constraint map](hyp:F), [a covariate reference](hyp:μ), [a raw nuisance map](hyp:η), [base densities](hyp:p,q), [a raw direction](hyp:d), and [an admitted direction set](hyp:S), assume [all constrained multiplier directions are admitted](hyp:hDomain) and [the statistical first derivative is linear there](hyp:hLinear). Given [a real coefficient and uniform derivative norm estimate](hyp:C,hBound), [the modulated derivative construction is a continuous real linear map from the constraint kernel into L2](goal). -/
noncomputable def derivativeCLM {Z₁ Z₂ W G : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : CountingLinf Z₁ →L[ℝ] G) (μ : Measure (Z₁ × Z₂))
    (η : (((Z₁ × Z₂) × W) → ℝ) → (Z₁ × Z₂ → ℝ) → Z₁ × Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (hDomain : ∀ u : LinearMap.ker F.toLinearMap, modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d ∈ S)
    (hLinear : LinearOnDomain S (nuisanceFirst μ η p q)) (C : ℝ)
    (hBound : ∀ u : LinearMap.ker F.toLinearMap,
      ‖nuisanceFirst μ η p q (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d)‖ ≤ C * ‖u‖) :
    LinearMap.ker F.toLinearMap →L[ℝ] Lp ℝ 2 μ :=
  (derivativeLinear F μ η p q d S hDomain hLinear).mkContinuous C hBound

/-- Fix [a finite-dimensional continuous constraint map](hyp:F), [the covariate references](hyp:μ₁,μ₂), [base densities](hyp:p,q), [both nuisance slice-value maps](hyp:valueγ,valueα), [a raw direction](hyp:d), and [an admitted direction set and pair relation](hyp:S,R). Assume [the original direction is admitted](hyp:hd), [both statistical nuisance maps satisfy the full L2 twice-directional regularity predicate](hyp:hΓ,hΑ), and [every constrained multiplier direction is admitted](hyp:hDomain). Under [uniform derivative estimates with the supplied coefficients](hyp:CΓ,CΑ,hΓBound,hΑBound), [both modulated L2 derivative classes equal the projected multiplier times their respective original derivative classes for every multiplier in the constraint kernel](goal). -/
lemma paired_uniform_derivative_identity {Z₁ Z₂ W G : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (F : CountingLinf Z₁ →L[ℝ] G) (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → Prop)
    (hd : d ∈ S)
    (hΓ : RawC2At (μ₁.prod μ₂) (rawGamma valueγ) p q S R)
    (hΑ : RawC2At (μ₁.prod μ₂) (rawAlpha valueα) p q S R)
    (hDomain : ∀ u : LinearMap.ker F.toLinearMap, modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d ∈ S)
    (CΓ CΑ : ℝ)
    (hΓBound : ∀ u : LinearMap.ker F.toLinearMap,
      ‖nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p q (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d)‖ ≤ CΓ * ‖u‖)
    (hΑBound : ∀ u : LinearMap.ker F.toLinearMap,
      ‖nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p q (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d)‖ ≤ CΑ * ‖u‖) :
    ∀ u : LinearMap.ker F.toLinearMap,
      nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p q (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d) =
        multiplierL2 (μ₁.prod μ₂) Prod.fst measurable_fst (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p q d) (u : CountingLinf Z₁) ∧
      nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p q (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d) =
        multiplierL2 (μ₁.prod μ₂) Prod.fst measurable_fst (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p q d) (u : CountingLinf Z₁) := by
  have hOrig : Assumptions.BumpDerivativeExistence μ₁ μ₂ p q valueγ valueα d := by
    obtain ⟨⟨a,ha,hMΓ⟩,hDΓ⟩ := hΓ.2.1 d hd
    obtain ⟨⟨b,hb,hMΑ⟩,hDΑ⟩ := hΑ.2.1 d hd
    refine ⟨⟨min a b,lt_min ha hb,?_⟩,hDΓ,hDΑ⟩
    intro t ht
    exact ⟨hMΓ t (ht.trans_le (min_le_left a b)),hMΑ t (ht.trans_le (min_le_right a b))⟩
  let DΓ := derivativeCLM F (μ₁.prod μ₂) (rawGamma valueγ) p q d S hDomain hΓ.2.2.2.1 CΓ hΓBound
  let DΑ := derivativeCLM F (μ₁.prod μ₂) (rawAlpha valueα) p q d S hDomain hΑ.2.2.2.1 CΑ hΑBound
  let MΓ := multiplierCLM (μ₁.prod μ₂) Prod.fst measurable_fst (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p q d)
  let MΑ := multiplierCLM (μ₁.prod μ₂) Prod.fst measurable_fst (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p q d)
  have hFiniteΓ (u : LinearMap.ker F.toLinearMap)
      (hFinite : (Set.range ((u : CountingLinf Z₁) : Z₁ → ℝ)).Finite) : DΓ u = MΓ (u : CountingLinf Z₁) := by
    have hFormula := (BumpFiniteModulationComponents.finite_range_nuisance_derivatives μ₁ μ₂ p q valueγ valueα d
      ((u : CountingLinf Z₁) : Z₁ → ℝ) (Lp.stronglyMeasurable (u : CountingLinf Z₁)).measurable hFinite hOrig).1
    apply Lp.ext
    filter_upwards [hFormula,multiplierL2_coe (μ₁.prod μ₂) Prod.fst measurable_fst
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p q d) (u : CountingLinf Z₁)] with z hF hM
    exact hF.trans hM.symm
  have hFiniteΑ (u : LinearMap.ker F.toLinearMap)
      (hFinite : (Set.range ((u : CountingLinf Z₁) : Z₁ → ℝ)).Finite) : DΑ u = MΑ (u : CountingLinf Z₁) := by
    have hFormula := (BumpFiniteModulationComponents.finite_range_nuisance_derivatives μ₁ μ₂ p q valueγ valueα d
      ((u : CountingLinf Z₁) : Z₁ → ℝ) (Lp.stronglyMeasurable (u : CountingLinf Z₁)).measurable hFinite hOrig).2
    apply Lp.ext
    filter_upwards [hFormula,multiplierL2_coe (μ₁.prod μ₂) Prod.fst measurable_fst
      (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p q d) (u : CountingLinf Z₁)] with z hF hM
    exact hF.trans hM.symm
  have hEqΓ := continuous_eq_of_constrained_finiteRange F (fun u => DΓ u)
    (fun u => MΓ (u : CountingLinf Z₁)) DΓ.continuous (MΓ.continuous.comp continuous_subtype_val) hFiniteΓ
  have hEqΑ := continuous_eq_of_constrained_finiteRange F (fun u => DΑ u)
    (fun u => MΑ (u : CountingLinf Z₁)) DΑ.continuous (MΑ.continuous.comp continuous_subtype_val) hFiniteΑ
  intro u
  exact ⟨congrFun hEqΓ u,congrFun hEqΑ u⟩

/-- For [a continuous constraint map](hyp:F), [covariate and outcome references with finite covariate product](hyp:μ₁,μ₂,μW), [a slice class and model](hyp:M,model), [the anchor and current laws](hyp:Phat,P,Q), [anchor and current raw densities](hyp:phat,p0,qhat,q0), and [direction gauges](hyp:normG,normK), assume [both norm-modulation inequalities](hyp:hModG,hModK). Use [the neighborhood cap and derivative-bound coefficients](hyp:r,L₁,L₂,hL₁), [both nuisance value maps](hyp:valueγ,valueα), [a regular base](hyp:hBase), [the source derivative bounds](hyp:hBounds), [reference domination by the anchor marginal](hyp:hAC), [a finite raw direction](hyp:d,hd), and [local admissibility of every constrained multiplier direction](hyp:hDomain). Then [one nonnegative constant bounds both modulated L2 first derivative norms by the multiplier norm throughout the constraint kernel](goal). -/
lemma source_derivative_norm_bounds {Z₁ Z₂ W G : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : CountingLinf Z₁ →L[ℝ] G)
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [IsFiniteMeasure (μ₁.prod μ₂)]
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hModG : BumpPresentationComponents.Family.NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (r L₁ L₂ : ℝ) (hL₁ : 0 ≤ L₁)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p0 q0)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat normG normK r valueγ valueα L₁ L₂)
    (hAC : (μ₁.prod μ₂) ≪ (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hDomain : ∀ u : LinearMap.ker F.toLinearMap,
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p0 q0
        (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : LinearMap.ker F.toLinearMap,
      ‖nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d)‖ ≤ C * ‖u‖ ∧
      ‖nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d)‖ ≤ C * ‖u‖ := by
  let A : ℝ := (measureUnivNNReal (μ₁.prod μ₂) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hdNorm : 0 ≤ rawDirectionNorm μ₁ μ₂ μW normG normK d := ENNReal.toReal_nonneg
  refine ⟨A * L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK d,
    mul_nonneg (mul_nonneg hA hL₁) hdNorm,?_⟩
  intro u
  let e := modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) d
  have hBudget := BumpPresentationComponents.Family.finite_modulation_norm_data μ₁ μ₂ μW normG normK hModG hModK d hd
    ((u : CountingLinf Z₁) : Z₁ → ℝ) (Lp.stronglyMeasurable (u : CountingLinf Z₁)).measurable
    ‖(u : CountingLinf Z₁)‖ (norm_nonneg _) (fun z => by
      simpa only [Real.norm_eq_abs] using counting_pointwise_bound (u : CountingLinf Z₁) z)
  have hB := (hBounds P Q p0 q0 hBase).1 e (hDomain u)
  have hC : 0 ≤ L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK e :=
    mul_nonneg hL₁ ENNReal.toReal_nonneg
  have hΓRef := BumpReferenceComponents.essential_bound_to_reference (μ₁.prod μ₂)
    (trainingMarginal Phat : Measure (Z₁ × Z₂)) hAC
    (l2First (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 e)
    (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK e) hC ((le_add_right le_rfl).trans hB)
  have hΑRef := BumpReferenceComponents.essential_bound_to_reference (μ₁.prod μ₂)
    (trainingMarginal Phat : Measure (Z₁ × Z₂)) hAC
    (l2First (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 e)
    (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK e) hC ((le_add_left le_rfl).trans hB)
  have hΓNorm : ‖nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 e‖ ≤
      A * (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK e) :=
    Lp.norm_le_of_ae_bound hC hΓRef
  have hΑNorm : ‖nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 e‖ ≤
      A * (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK e) :=
    Lp.norm_le_of_ae_bound hC hΑRef
  have hGrowth : A * (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK e) ≤
      (A * L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK d) * ‖u‖ := by
    calc
      _ ≤ A * (L₁ * (‖(u : CountingLinf Z₁)‖ * rawDirectionNorm μ₁ μ₂ μW normG normK d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget.2 hL₁) hA
      _ = _ := by
        change A * (L₁ * (‖u‖ * rawDirectionNorm μ₁ μ₂ μW normG normK d)) =
          (A * L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK d) * ‖u‖
        ring
  exact ⟨hΓNorm.trans hGrowth,hΑNorm.trans hGrowth⟩

end Papers.GeneralFunctional.BumpOperatorComponents
