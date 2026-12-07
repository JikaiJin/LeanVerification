module
public import Papers.GeneralFunctional.Helpers.PartitionModel
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.BumpedSlices
public import Papers.GeneralFunctional.Helpers.ModulationMeasures
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
/-! Actual law realizations of centered modulated paths. -/

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.BumpPathComponents
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- For [a multiplier](hyp:ψ), [a bound](hyp:C), and [its measurable positive-bound certificate](hyp:hψ), [division by C gives a measurable multiplier bounded in absolute value by one at every point](goal). -/
lemma normalized_bump (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C) :
    Measurable (fun x => ψ x/C) ∧ ∀ x, |ψ x/C| ≤ 1 := by
  refine ⟨hψ.1.div_const C,?_⟩
  intro x
  rw [abs_div,abs_of_pos hψ.2.1]
  exact (div_le_one hψ.2.1).mpr (hψ.2.2 x)
/-- For [the coordinate references](hyp:μ₁,μ₂,μW), [a raw paired direction](hyp:d), [a multiplier](hyp:ψ), [a nonzero normalization constant](hyp:C,hC), and [centering of the original modulated direction](hyp:hcenter), [division of the multiplier by C preserves both signed-measure centering equalities](goal). -/
lemma normalized_centered (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (C : ℝ) (hC : C ≠ 0)
    (hcenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    RawCentered μ₁ μ₂ μW (modulateRaw (fun x => ψ x/C) d) := by
  constructor
  · exact normalized_modulation_centered ((μ₁.prod μ₂).prod μW) d.1 (fun o => ψ o.1.1) C hC hcenter.1
  · exact normalized_modulation_centered (μ₁.prod μ₂) d.2 (fun z => ψ z.1) C hC hcenter.2
/-- For [a reference measure](hyp:μ), [a density and multiplier](hyp:g,ψ), [real normalization and path scalars](hyp:C,s), and [a nonzero normalization constant](hyp:hC), [the normalized density at scalar s*C represents the same signed increment as the original modulated density at scalar s](goal). -/
lemma rescaled_signed_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g ψ : Ω → ℝ) (C s : ℝ) (hC : C ≠ 0) :
    (s*C) • μ.withDensityᵥ (fun x => ψ x/C*g x) = s • μ.withDensityᵥ (fun x => ψ x*g x) := by
  rw [normalized_modulation_measure μ g ψ C hC,smul_smul]
  congr 1
  field_simp
/-- For [the coordinate references](hyp:μ₁,μ₂,μW), [a paired-law model](hyp:model), [anchor laws](hyp:Phat,Qhat), [a raw direction and modulation radius](hyp:d,rmod), and [modulation closure](hyp:hmod), take [a multiplier with its positive uniform bound certificate](hyp:ψ,C,hψ). Under [both centering equalities](hyp:hcenter) and [the scaled path-parameter bound](hyp:s,hs), [actual training and target probability laws exist in the model with exactly the prescribed signed increments](goal). -/
lemma modulated_endpoint_laws (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod)
    (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hcenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) (s : ℝ) (hs : |s| ≤ C⁻¹*rmod) :
    ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
      (P : Measure _).toSignedMeasure = (Phat : Measure _).toSignedMeasure+
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
      (Q : Measure _).toSignedMeasure = (Qhat : Measure _).toSignedMeasure+
        s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧ (P,Q) ∈ model := by
  obtain ⟨hnm,hnb⟩ := normalized_bump ψ C hψ
  have hnc := normalized_centered μ₁ μ₂ μW d ψ C hψ.2.1.ne' hcenter
  have hsc : |s*C| ≤ rmod := by
    rw [abs_mul,abs_of_pos hψ.2.1]
    calc
      _ ≤ (C⁻¹*rmod)*C := mul_le_mul_of_nonneg_right hs hψ.2.1.le
      _ = rmod := by field_simp [hψ.2.1.ne']
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := hmod.2 (fun x => ψ x/C) hnm hnb hnc (s*C) hsc
  refine ⟨P,Q,?_,?_,hPQ⟩
  · simpa only [modulateRaw,rescaled_signed_density _ _ _ C s hψ.2.1.ne'] using hP
  · simpa only [modulateRaw,rescaled_signed_density _ _ _ C s hψ.2.1.ne'] using hQ
/-- For [a reference measure](hyp:μ), [a measurable integrable density with finite essential supremum](hyp:g,hgm,hgi,hgb), [a measurable multiplier](hyp:ψ,hψ), and [its pointwise absolute bound](hyp:C,hb), [the multiplied density is measurable, integrable and has finite essential supremum](goal). -/
lemma bounded_density_properties {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g ψ : Ω → ℝ) (C : ℝ) (hgm : Measurable g) (hgi : Integrable g μ)
    (hgb : eLpNorm g ⊤ μ < ⊤) (hψ : Measurable ψ) (hb : ∀ x, |ψ x| ≤ C) :
    Measurable (fun x => ψ x*g x) ∧ Integrable (fun x => ψ x*g x) μ ∧
      eLpNorm (fun x => ψ x*g x) ⊤ μ < ⊤ := by
  have hm : MemLp g ⊤ μ := ⟨hgm.aestronglyMeasurable,hgb⟩
  refine ⟨hψ.mul hgm,bounded_modulation_integrable μ g ψ hgi hψ C hb,?_⟩
  apply (hm.of_le_mul (c := C) (hψ.mul hgm).aestronglyMeasurable ?_).2
  exact Filter.Eventually.of_forall (fun x => by
    simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _))
/-- For [the coordinate references](hyp:μ₁,μ₂,μW), [a paired-law model and its density selectors](hyp:model,p,q), [represented anchor laws](hyp:Phat,Qhat,hp,hq), and [represented densities for every model pair](hyp:hrep), use [a raw direction with measurable integrable bounded components](hyp:d,hdg,hdk), [a modulation radius and its closure certificate](hyp:rmod,hmod), and [a bounded measurable multiplier](hyp:ψ,C,hψ). Given [centering](hyp:hcenter) and [an allowed parameter](hyp:s,hs), [actual model laws realize both signed increments and the literal affine densities, with finite selected-density distances from the anchors](goal). -/
lemma full_modulated_endpoint_laws
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat (p Phat))
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat (q Qhat))
    (hrep : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2))
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hdg : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧ eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) < ⊤)
    (hdk : Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) < ⊤)
    (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod)
    (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hcenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) (s : ℝ) (hs : |s| ≤ C⁻¹*rmod) :
    ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
      (P : Measure _).toSignedMeasure = (Phat : Measure _).toSignedMeasure+
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
      (Q : Measure _).toSignedMeasure = (Qhat : Measure _).toSignedMeasure+
        s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧ (P,Q) ∈ model ∧
      RepresentsDensity ((μ₁.prod μ₂).prod μW) P (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 s) ∧
      RepresentsDensity (μ₁.prod μ₂) Q (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 s) ∧
      densityDistance ((μ₁.prod μ₂).prod μW) (p P) (p Phat) < ⊤ ∧
      densityDistance (μ₁.prod μ₂) (q Q) (q Qhat) < ⊤ := by
  have hg := bounded_density_properties ((μ₁.prod μ₂).prod μW) d.1 (fun o => ψ o.1.1) C
    hdg.1 hdg.2.1 hdg.2.2 (hψ.1.comp (measurable_fst.comp measurable_fst)) (fun o => hψ.2.2 o.1.1)
  have hk := bounded_density_properties (μ₁.prod μ₂) d.2 (fun z => ψ z.1) C
    hdk.1 hdk.2.1 hdk.2.2 (hψ.1.comp measurable_fst) (fun z => hψ.2.2 z.1)
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := modulated_endpoint_laws μ₁ μ₂ μW model Phat Qhat d rmod hmod ψ C hψ hcenter s hs
  obtain ⟨hpP,hqQ⟩ := hrep (P,Q) hPQ
  exact ⟨P,Q,hP,hQ,hPQ,
    presented_affine_density _ Phat P (p Phat) (p P) _ hp hpP hg.1 hg.2.1 s hP,
    presented_affine_density _ Qhat Q (q Qhat) (q Q) _ hq hqQ hk.1 hk.2.1 s hQ,
    DensityPresentationComponents.affine_density_error_lt_top _ Phat P (p Phat) (p P) _ hp hpP hg.1 hg.2.1 hg.2.2 s hP,
    DensityPresentationComponents.affine_density_error_lt_top _ Qhat Q (q Qhat) (q Q) _ hq hqQ hk.1 hk.2.1 hk.2.2 s hQ⟩
/-- For [the coordinate references](hyp:μ₁,μ₂,μW), [a paired-law model with density selectors](hyp:model,p,q), [represented anchors](hyp:Phat,Qhat,hp,hq), and [density representations throughout the model](hyp:hrep), use [a raw direction with measurable integrable bounded components](hyp:d,hdg,hdk). Under [modulation closure at the supplied radius](hyp:rmod,hmod), [a bounded measurable multiplier](hyp:ψ,C,hψ), and [both centering conditions](hyp:hcenter), [the modulated signed measures form a complete feasible joint perturbation](goal), including a positive common path radius and both finite density-distance conditions. -/
lemma modulated_joint_perturbation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat (p Phat))
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat (q Qhat))
    (hrep : ∀ PQ ∈ model, RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2))
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hdg : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧ eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) < ⊤)
    (hdk : Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) < ⊤)
    (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod)
    (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hcenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d))  :
    Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model Phat Qhat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) := by
  have hg := bounded_density_properties ((μ₁.prod μ₂).prod μW) d.1 (fun o => ψ o.1.1) C
    hdg.1 hdg.2.1 hdg.2.2 (hψ.1.comp (measurable_fst.comp measurable_fst)) (fun o => hψ.2.2 o.1.1)
  have hk := bounded_density_properties (μ₁.prod μ₂) d.2 (fun z => ψ z.1) C
    hdk.1 hdk.2.1 hdk.2.2 (hψ.1.comp measurable_fst) (fun z => hψ.2.2 z.1)
  refine ⟨⟨hcenter.1,hcenter.2,⟨_,hg.1,hg.2.1,rfl,hg.2.2⟩,⟨_,hk.1,hk.2.1,rfl,hk.2.2⟩⟩,
    C⁻¹*rmod,mul_pos (inv_pos.mpr hψ.2.1) hmod.1,?_⟩
  intro s hs
  obtain ⟨P,Q,hP,hQ,hPQ,_hp,_hq,hdfg,hdfk⟩ :=
    full_modulated_endpoint_laws μ₁ μ₂ μW model p q Phat Qhat hp hq hrep d rmod hdg hdk hmod ψ C hψ hcenter s hs
  exact ⟨P,Q,hP,hQ,hPQ,hdfg,hdfk⟩
/-- For [the coordinate references](hyp:μ₁,μ₂,μW), [training and target direction gauges](hyp:normG,normK), [their norm certificates](hyp:hG,hK), and [a finite raw paired direction](hyp:d,hd), [both component densities are measurable, integrable and essentially bounded](goal). The density bounds are consequences of the supplied direction norms. -/
lemma original_direction_bounds (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    (Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧ eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) < ⊤) ∧
    (Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) < ⊤) := by
  have hsum := hd.2.2.2.2
  refine ⟨⟨hd.1,hd.2.1,?_⟩,⟨hd.2.2.1,hd.2.2.2.1,?_⟩⟩
  · exact (hG.2.2.2.2 d.1 hd.2.1).trans_lt ((le_add_right le_rfl).trans_lt hsum)
  · exact (hK.2.2.2.2 d.2 hd.2.2.2.1).trans_lt ((le_add_left le_rfl).trans_lt hsum)
/-- For [the coordinate references, slice class and coupled model selectors](hyp:μ₁,μ₂,μW,M,p,q,coupling), [anchor laws](hyp:Phat,Qhat), [direction gauges with their certificates](hyp:normG,normK,hG,hK), and [anchor admissibility](hyp:h_anchor), use [a finite raw direction](hyp:d,hfinite), [modulation closure](hyp:rmod,hmod), [a bounded measurable multiplier](hyp:ψ,C,hψ), and [centering](hyp:hcenter). Then [the modulated measures are a feasible joint perturbation and every allowed path parameter has actual model laws with both literal affine density representations and finite selected-density distances](goal). -/
lemma original_path_prerequisites
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat (p Phat) (q Qhat))
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (hfinite : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hmod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat d rmod)
    (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C)
    (hcenter : Assumptions.BumpCentering μ₁ μ₂ μW d ψ) :
    Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
    (∀ s : ℝ, |s| ≤ C⁻¹*rmod →
    ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
      (P : Measure _).toSignedMeasure = (Phat : Measure _).toSignedMeasure+
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
      (Q : Measure _).toSignedMeasure = (Qhat : Measure _).toSignedMeasure+
        s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧ (P,Q) ∈ feasibleModel μ₁ μ₂ μW M p q coupling ∧
      RepresentsDensity ((μ₁.prod μ₂).prod μW) P (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 s) ∧
      RepresentsDensity (μ₁.prod μ₂) Q (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 s) ∧
      densityDistance ((μ₁.prod μ₂).prod μW) (p P) (p Phat) < ⊤ ∧
      densityDistance (μ₁.prod μ₂) (q Q) (q Qhat) < ⊤) := by
  have hrep : ∀ PQ ∈ feasibleModel μ₁ μ₂ μW M p q coupling,
      RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧ RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    intro PQ hPQ
    obtain ⟨hp,hq,_⟩ := hPQ
    exact ⟨hp,hq⟩
  obtain ⟨hdg,hdk⟩ := original_direction_bounds μ₁ μ₂ μW normG normK hG hK d hfinite
  refine ⟨modulated_joint_perturbation μ₁ μ₂ μW _ p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hrep d rmod hdg hdk hmod.2.1 ψ C hψ hcenter,?_⟩
  intro s hs
  exact full_modulated_endpoint_laws μ₁ μ₂ μW _ p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hrep d rmod hdg hdk hmod.2.1 ψ C hψ hcenter s hs
omit [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W] in
/-- For [fixed anchor densities](hyp:phat,qhat), [fixed regression and auxiliary slice-value maps](hyp:valueγ,valueα), [a raw paired direction](hyp:d), [a multiplier](hyp:ψ), and [existence of the original pointwise scalar derivatives](hyp:hraw), [the two raw derivatives of the modulated path equal the original raw derivatives multiplied by the first-coordinate multiplier](goal). These are pointwise scalar derivative identities under the explicit raw existence premise. -/
lemma raw_derivative_modulation
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (hraw : Assumptions.RawBumpDerivativeExistence phat qhat valueγ valueα d) :
    (∀ z, rawFirst (rawGamma valueγ) phat qhat (modulateRaw ψ d) z =
      ψ z.1*rawFirst (rawGamma valueγ) phat qhat d z) ∧
    (∀ z, rawFirst (rawAlpha valueα) phat qhat (modulateRaw ψ d) z =
      ψ z.1*rawFirst (rawAlpha valueα) phat qhat d z) := by
  constructor
  · intro z
    have h := modulated_gamma_hasDerivAt valueγ phat d.1 ψ z _ (hraw z).1
    exact h.deriv
  · intro z
    have h := modulated_alpha_hasDerivAt valueα phat d.1 qhat d.2 ψ z _ (hraw z).2
    exact h.deriv
omit [MeasurableSpace W] in
/-- For [a covariate reference](hyp:μ), [a raw nuisance map](hyp:η), [base densities](hyp:p,q), [a raw paired direction](hyp:d), and [a real constant multiplier](hyp:c), [the statistical L2 first derivative for the constantly modulated direction is c times the original derivative class](goal). The identity concerns the fixed total derivative construction and does not require a separate differentiability premise. -/
lemma constant_nuisanceFirst
    (μ : Measure (Z₁ × Z₂))
    (η : ((Z₁ × Z₂) × W → ℝ) → (Z₁ × Z₂ → ℝ) → Z₁ × Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (c : ℝ) :
    nuisanceFirst μ η p q (modulateRaw (fun _ => c) d) = c • nuisanceFirst μ η p q d := by
  let F := fun t => presentationL2 μ (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
  have hpath : (fun t => presentationL2 μ (η
      (Definitions.affineDensity p (modulateRaw (fun _ => c) d).1 t)
      (Definitions.affineDensity q (modulateRaw (fun _ => c) d).2 t))) = (fun t => F (c*t)) := by
    funext t
    dsimp only [F]
    congr 2
    · funext o
      simp only [Definitions.affineDensity,modulateRaw]
      ring
    · funext z
      simp only [Definitions.affineDensity,modulateRaw]
      ring
  unfold nuisanceFirst
  rw [hpath,deriv_comp_mul_left]
  simp only [mul_zero]
  rfl
-- keep: Currently unused saved-checkpoint/API compatibility endpoint constant_l2First in BumpPathComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace W] in
/-- For [a covariate reference](hyp:μ), [a raw nuisance map](hyp:η), [base densities](hyp:p,q), [a raw paired direction](hyp:d), and [a real constant multiplier](hyp:c), [the selected function representing the modulated L2 derivative agrees almost everywhere with c times the original selected derivative function](goal). Equality is under the supplied reference. -/
lemma constant_l2First
    (μ : Measure (Z₁ × Z₂))
    (η : ((Z₁ × Z₂) × W → ℝ) → (Z₁ × Z₂ → ℝ) → Z₁ × Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (c : ℝ) :
    l2First μ η p q (modulateRaw (fun _ => c) d) =ᵐ[μ]
      (fun z => c*l2First μ η p q d z) := by
  unfold l2First
  rw [constant_nuisanceFirst]
  exact Lp.coeFn_smul c (nuisanceFirst μ η p q d)

end Papers.GeneralFunctional.BumpPathComponents
