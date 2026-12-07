module
public import Papers.GeneralFunctional.Helpers.PopulationTubeGeometry
public import Papers.GeneralFunctional.BumpCoefficientPathComponents
public import Papers.GeneralFunctional.BumpPathComponents

/-! One multiplier-independent cap localizes the complete centered-modulation rectangles. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction

/-- For [the references, raw direction and budget](hyp:μ,ν,d,B),
[the density budget](goal) records component measurability, integrability and both essential bounds. -/
def DirectionDensityBudget {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (ν : Measure Z) (d : RawDirection Z W) (B : ℝ) : Prop :=
  Measurable d.1 ∧ Integrable d.1 μ ∧ Measurable d.2 ∧ Integrable d.2 ν ∧
    eLpNorm d.1 ⊤ μ ≤ ENNReal.ofReal B ∧ eLpNorm d.2 ⊤ ν ≤ ENNReal.ofReal B

/-- [A multiplier bounded by one](hyp:hκ) retains [the same essential density bound](goal),
for [the reference, density, multiplier and nonnegative budget](hyp:μ,g,κ,B,hB,hg). -/
lemma bounded_multiplier_density_budget {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g κ : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : eLpNorm g ⊤ μ ≤ ENNReal.ofReal B) (hκ : ∀ x, |κ x| ≤ 1) :
    eLpNorm (fun x => κ x * g x) ⊤ μ ≤ ENNReal.ofReal B := by
  have h := BumpCommonRadiusComponents.coefficient_density_distance μ
    (fun _ => 0) (fun _ => 0) g g κ 1 B (by norm_num) hB
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hg hκ
  simpa only [densityDistance,Definitions.affineDensity,zero_add,one_mul,sub_zero] using h

/-- [Measurable bounded modulation](hyp:hψm,hψb) preserves [the full component density budget](goal),
for [the references, raw direction and nonnegative budget](hyp:μ₁,μ₂,μW,d,B,hB,hD,ψ). -/
lemma modulated_direction_density_budget {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W) (B : ℝ) (hB : 0 ≤ B)
    (hD : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d B)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hψb : ∀ x, |ψ x| ≤ 1) :
    DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (modulateRaw ψ d) B := by
  obtain ⟨hgm,hgi,hkm,hki,hgb,hkb⟩ := hD
  have hmg : Measurable (fun o : (Z₁ × Z₂) × W => ψ o.1.1) :=
    hψm.comp (measurable_fst.comp measurable_fst)
  have hmk : Measurable (fun z : Z₁ × Z₂ => ψ z.1) := hψm.comp measurable_fst
  have hG := BumpPathComponents.bounded_density_properties ((μ₁.prod μ₂).prod μW) d.1
    (fun o => ψ o.1.1) 1 hgm hgi (lt_of_le_of_lt hgb ENNReal.ofReal_lt_top) hmg
    (fun o => hψb o.1.1)
  have hK := BumpPathComponents.bounded_density_properties (μ₁.prod μ₂) d.2
    (fun z => ψ z.1) 1 hkm hki (lt_of_le_of_lt hkb ENNReal.ofReal_lt_top) hmk
    (fun z => hψb z.1)
  refine ⟨hG.1,hG.2.1,hK.1,hK.2.1,?_,?_⟩
  · exact bounded_multiplier_density_budget ((μ₁.prod μ₂).prod μW) d.1
      (fun o => ψ o.1.1) B hB hgb (fun o => hψb o.1.1)
  · exact bounded_multiplier_density_budget (μ₁.prod μ₂) d.2
      (fun z => ψ z.1) B hB hkb (fun z => hψb z.1)

/-- [The full source rectangles](hyp:hRect) and [four fixed component budgets](hyp:hD₀,hD₁,hE₀,hE₁)
give [one positive smaller cap covering both entire centered-modulation rectangles inside the local model](goal),
for [the references, model, anchor laws and densities, source caps, directions and bounds](hyp:μ₁,μ₂,μW,full,Phat,Qhat,phat,qhat,hp,hq,b₀,B,η,ct,hb₀,hB,hη,hsmall,hpLower,hqLower,d₀,d₁,e₀,e₁,hct).
The cap precedes every multiplier and both times. -/
lemma lawTwoStepFeasibility_local {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (full : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat phat)
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat qhat)
    (b₀ B η ct : ℝ) (hb₀ : 0 < b₀) (hB : 0 ≤ B) (hη : 0 < η)
    (hsmall : η ≤ b₀ / 2) (hct : 0 < ct)
    (hpLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ phat o)
    (hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ qhat z)
    (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
    (hD₀ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d₀ B)
    (hD₁ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d₁ B)
    (hE₀ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e₀ B)
    (hE₁ : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e₁ B)
    (hRect : RawCommonVersionsProposal.LawTwoStepFeasibility μ₁ μ₂ μW full Phat Qhat d₀ d₁ e₀ e₁ ct) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ ct ∧
      RawCommonVersionsProposal.LawTwoStepFeasibility μ₁ μ₂ μW
        (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η)
        Phat Qhat d₀ d₁ e₀ e₁ τ := by
  obtain ⟨τ,hτ,hτct,hBudget⟩ := positive_two_parameter_time ct η B hct hη hB
  let small := LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η
  refine ⟨τ,hτ,hτct,?_⟩
  intro ψ hψm hψb
  have hDm₀ := modulated_direction_density_budget μ₁ μ₂ μW d₀ B hB hD₀ ψ hψm hψb
  have hDm₁ := modulated_direction_density_budget μ₁ μ₂ μW d₁ B hB hD₁ ψ hψm hψb
  have hEm₀ := modulated_direction_density_budget μ₁ μ₂ μW e₀ B hB hE₀ ψ hψm hψb
  have hEm₁ := modulated_direction_density_budget μ₁ μ₂ μW e₁ B hB hE₁ ψ hψm hψb
  have hPair (d e : RawDirection (Z₁ × Z₂) W)
      (hd : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d B)
      (he : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e B)
      (hFull : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW full Phat Qhat d e ct ct) :
      RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW small Phat Qhat d e τ τ := by
    intro s t hs ht
    obtain ⟨P,Q,hP,hQ,hFullMember⟩ := hFull s t (hs.trans hτct) (ht.trans hτct)
    obtain ⟨hdgm,hdgi,hdkm,hdki,hdgb,hdkb⟩ := hd
    obtain ⟨hegm,hegi,hekm,heki,hegb,hekb⟩ := he
    have hTube := lawTube_of_two_parameter_signed ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat Qhat phat qhat hp hq b₀ B η hb₀ hB hη.le hsmall hpLower hqLower
      d e hdgm hdgi hdkm hdki hegm hegi hekm heki hdgb hdkb hegb hekb
      s t (hBudget s t hs ht) P Q hP hQ
    exact ⟨P,Q,hP,hQ,⟨hFullMember,hTube⟩⟩
  constructor
  · intro hc₀ hc₁
    exact hPair _ _ hDm₀ hDm₁ ((hRect ψ hψm hψb).1 hc₀ hc₁)
  · intro hc₀ hc₁
    exact hPair _ _ hEm₀ hEm₁ ((hRect ψ hψm hψb).2 hc₀ hc₁)

/-- [A full-model centered-modulation path](hyp:hMod) with [one fixed density budget](hyp:hD)
yields [a centered-modulation path in the internal local model](goal),
for [the references, model, anchor laws, represented densities, positive floor and neighborhood data](hyp:μ₁,μ₂,μW,full,Phat,Qhat,phat,qhat,hp,hq,b₀,B,η,hb₀,hB,hη,hsmall,hpLower,hqLower,d).
The positive radius is fixed before the multiplier and signed time vary. -/
lemma z1ModulationPath_local {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (full : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat phat)
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat qhat)
    (b₀ B η : ℝ) (hb₀ : 0 < b₀) (hB : 0 ≤ B) (hη : 0 < η) (hsmall : η ≤ b₀ / 2)
    (hpLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ phat o)
    (hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ qhat z)
    (d : RawDirection (Z₁ × Z₂) W)
    (hD : DirectionDensityBudget ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d B)
    (hMod : Assumptions.Z1ModulationPath μ₁ μ₂ μW full Phat Qhat d.1 d.2) :
    Assumptions.Z1ModulationPath μ₁ μ₂ μW
      (LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) full phat qhat η)
      Phat Qhat d.1 d.2 := by
  obtain ⟨a,ha,hPath⟩ := hMod
  obtain ⟨τ,hτ,hτa,hBudget⟩ := positive_two_parameter_time a η B ha hη hB
  refine ⟨τ,hτ,?_⟩
  intro ψ hψm hψb
  dsimp only
  intro hGzero hKzero t ht
  obtain ⟨P,Q,hP,hQ,hFull⟩ := hPath ψ hψm hψb hGzero hKzero t (ht.trans hτa)
  have hm := modulated_direction_density_budget μ₁ μ₂ μW d B hB hD ψ hψm hψb
  obtain ⟨hgm,hgi,hkm,hki,hgb,hkb⟩ := hm
  have hbudget : (|t| + |(0 : ℝ)|) * B ≤ η :=
    hBudget t 0 ht (by simpa only [abs_zero] using hτ.le)
  have hTube := lawTube_of_two_parameter_signed ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat phat qhat hp hq b₀ B η hb₀ hB hη.le hsmall hpLower hqLower
    (modulateRaw ψ d) (0 : RawDirection (Z₁ × Z₂) W)
    hgm hgi hkm hki measurable_zero (by simp) measurable_zero (by simp)
    hgb hkb (by simp) (by simp) t 0 hbudget P Q
    (by simpa only [zero_smul,add_zero,modulateRaw] using hP)
    (by simpa only [zero_smul,add_zero,modulateRaw] using hQ)
  exact ⟨P,Q,hP,hQ,⟨hFull,hTube⟩⟩

end Papers.GeneralFunctional.PopulationModelRestriction
