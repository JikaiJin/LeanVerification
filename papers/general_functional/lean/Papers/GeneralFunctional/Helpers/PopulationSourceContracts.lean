module
public import Papers.GeneralFunctional.Helpers.PopulationInvariance
public import Papers.GeneralFunctional.Helpers.PopulationBumpedSliceOwner
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-! Source contracts with reference regression and population auxiliary classes. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.PopulationSourceContracts
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [coordinate reference measures](hyp:μ₁,μ₂), [an outcome reference measure](hyp:μW),
[a conditional slice class](hyp:M), [a model of training and target laws](hyp:model),
[reference-space regression classes](hyp:γC), and [auxiliary classes in each training law's L2 space](hyp:αPop),
[population conditional slice dependence](goal) means that there exist fixed fibre maps and pointwise versions
that identify both nuisance classes on every admissible density presentation. -/
-- @node: ass:conditional-slice-dependence
def SourceConditionalSliceDependencePopulation
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    : Prop :=
  ∃ (Γγ : Z₁ → (Z₂ × W → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\gamma(fibre L2 carrier)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\alpha(fibre L2 carrier)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ),
    PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γC αPop Γγ Γα valueγ valueα

/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), [a conditional slice class](hyp:M),
[a law model](hyp:model), [regression and population auxiliary classes](hyp:γC,αPop),
[their fibre L2 maps](hyp:Γγ,Γα), [their pointwise slice versions](hyp:valueγ,valueα),
[anchor training and target laws](hyp:Phat,Qhat), [anchor densities](hyp:phat,qhat),
[a raw perturbation direction](hyp:d), and [a time radius](hyp:a),
[the parametric population version condition](goal) requires both
[agreement of the fixed versions with the nuisance classes on every admissible presentation](step:1)
and [one common affine presentation identifying those classes throughout the whole original path](step:2). -/
-- @node: ass:bk-owner-2
def SourceOwner2Population
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    (Γγ : Z₁ → (Z₂ × W → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\gamma(fibre L2 carrier)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\alpha(fibre L2 carrier)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ) : Prop :=
  PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γC αPop Γγ Γα valueγ valueα ∧
  PopulationBumpedSliceOwner.OriginalPathNuisanceVersions μ₁ μ₂ μW M model
    Phat Qhat phat qhat d a γC αPop valueγ valueα

/-- If [the parametric population version condition holds](hyp:h),
[the fixed fibre maps and pointwise versions identify the population nuisance classes on every admissible presentation](goal). -/
lemma sourceOwner2Population_raw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    (Γγ : Z₁ → (Z₂ × W → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\gamma(fibre L2 carrier)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) →
      Lp ℝ 2 μ₂) -- @realizes \Gamma_\alpha(fibre L2 carrier)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (h : SourceOwner2Population μ₁ μ₂ μW M model γC αPop Γγ Γα valueγ valueα
      Phat Qhat phat qhat d a) :
    PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γC αPop Γγ Γα valueγ valueα := h.1

/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), [a slice class](hyp:M),
[a law model](hyp:model), [reference-space regression and population auxiliary classes](hyp:γC,αPop),
[anchor laws](hyp:Phat,Qhat), [anchor densities](hyp:phat,qhat),
[pointwise regression and auxiliary slice versions](hyp:valueγ,valueα),
[two raw directions](hyp:d₀,e₀), and [a time cap](hyp:ct),
[the population invariance condition at pin 96](goal) requires compatible versions in the fixed anchor L2 space
that remain equal to their anchor values along the respective full original paths. -/
def SourcePin96Population
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      Lp ℝ 2 (μ₁.prod μ₂)) -- @realizes \gamma(reference L2 carrier)
    (αPop : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  PopulationModelRestriction.SourceAnchorInvariantDirections μ₁ μ₂ μW M model
    Phat Qhat phat qhat γC αPop valueγ valueα d₀ e₀ ct
end Papers.GeneralFunctional.PopulationSourceContracts


namespace Papers.GeneralFunctional.PhysicalSource
open MeasureTheory
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), [training and target anchor laws](hyp:P,Q),
[a law-indexed pointwise regression](hyp:γRaw), [a law-indexed pointwise auxiliary](hyp:αRaw),
[two raw directions](hyp:d₀,e₀), and [a time cap](hyp:ct),
[the physical population invariance condition at pin 96](goal) requires both nuisance curves to represent
unchanging elements of the anchor L2 space throughout their respective original intervals. -/
-- @node: ass:pin-96
def SourcePin96Population
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (d₀ e₀ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  SourceAnchorInvariantDirections μ₁ μ₂ μW P Q γRaw αRaw d₀ e₀ ct
end Papers.GeneralFunctional.PhysicalSource


namespace Papers.GeneralFunctional.PhysicalSource
open MeasureTheory
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- If [the slice class is convex and integrable](hyp:hConvex) and
[fixed fibre maps and pointwise versions identify the nuisance classes on every admissible presentation in the feasible-law model](hyp:hRaw),
[those same versions admit common compatible presentations for the full original and modulated paths at the chosen anchor laws](goal). -/
-- @node: compatibleOwner_of_source_law_model
lemma compatibleOwner_of_source_law_model (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
      ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (hConvex : Assumptions.SliceClassConvex μ₂ μW M)
    (hRaw : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) γClass αClass Γγ Γα valueγ valueα) :
    PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) γClass αClass Γγ Γα valueγ valueα
      (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂) Phat Qhat := by
  classical
  refine ⟨hRaw, ?_⟩
  intro g k a rmod hMember hp hq hg hgi hk hki _hgBound _hkBound ha hrmod hPath hMod
  let ps := AdmissibleDensityChoices.training μ₁ μ₂ μW M
  let qs := AdmissibleDensityChoices.target μ₁ μ₂
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  change feasibleModel μ₁ μ₂ μW M ps qs coupling =
    FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling at hModel
  have hCenterG : (((μ₁.prod μ₂).prod μW).withDensityᵥ g) Set.univ = 0 := by
    have h := congrArg (fun v : SignedMeasure ((Z₁ × Z₂) × W) => v Set.univ)
      (hPath a (by rw [abs_of_pos ha])).1
    simp only [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.real, measure_univ, ENNReal.toReal_one, VectorMeasure.add_apply,
      VectorMeasure.smul_apply, smul_eq_mul] at h
    nlinarith
  have hCenterK : ((μ₁.prod μ₂).withDensityᵥ k) Set.univ = 0 := by
    have h := congrArg (fun v : SignedMeasure (Z₁ × Z₂) => v Set.univ)
      (hPath a (by rw [abs_of_pos ha])).2.1
    simp only [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.real, measure_univ, ENNReal.toReal_one, VectorMeasure.add_apply,
      VectorMeasure.smul_apply, smul_eq_mul] at h
    nlinarith
  have hModOne := hMod (fun _ => 1) 1 measurable_const (by norm_num)
    (fun _ => by simp)
  simp only [one_mul, inv_one] at hModOne
  let A := max a rmod
  have hA : 0 < A := ha.trans_le (le_max_left _ _)
  have hLarge : ∀ t : ℝ, |t| ≤ A →
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t : Measure _).toSignedMeasure =
        (Phat : Measure _).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ g ∧
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ k) t : Measure _).toSignedMeasure =
        (Qhat : Measure _).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ k ∧
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t,
        signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ k) t) ∈
        feasibleModel μ₁ μ₂ μW M ps qs coupling := by
    intro t ht
    have hAt := if har : rmod ≤ a then hPath t (by simpa [A, max_eq_left har] using ht)
      else hModOne hCenterG hCenterK t (by simpa [A, max_eq_right (le_of_not_ge har)] using ht)
    exact ⟨hAt.1, hAt.2.1, by simpa only [hModel] using hAt.2.2⟩
  let C := RawCommonVersionsProposal.commonFiniteLawPresentation_of_law_paths
    μ₁ μ₂ μW M hConvex.1 ps qs coupling Phat Qhat
    (by simpa only [hModel] using hMember) 1 (by norm_num) A hA
    (fun _ : Fin 1 => (g,k)) (fun _ => ⟨hg,hgi,hk,hki⟩)
    (by intro i t ht; exact ⟨_,_,hLarge t ht⟩)
  refine ⟨C.p0,C.q0,(C.e 0).1,(C.e 0).2,C.p0_ae,C.q0_ae,
    (C.e_ae 0).1,(C.e_ae 0).2,?_,?_⟩
  · intro t ht
    have hAt := hLarge t (ht.trans (le_max_left _ _))
    have hAd := C.admissible_family (fun _ _ => 1) (fun _ => measurable_const)
      (fun _ _ => by norm_num) (fun _ => t)
      (by intro i; simpa only [Nat.cast_one, div_one] using ht.trans (le_max_left a rmod))
      _ _ hAt.2.2 (by simpa using hAt.1) (by simpa using hAt.2.1)
    simp only [Fin.sum_univ_one, mul_one] at hAd
    have hAd' : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
        (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling)
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t)
        (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ k) t)
        (Definitions.affineDensity C.p0 (C.e 0).1 t)
        (Definitions.affineDensity C.q0 (C.e 0).2 t) := by
      rw [hModel] at hAd
      convert hAd using 1 <;> rfl
    refine ⟨hAd', ?_, ?_, (hRaw _ _ _ _ hAd').1, (hRaw _ _ _ _ hAd').2.1⟩
    · apply PopulationBumpedSliceOwner.representsDensity_rebase _ _ _ _ hAd'.2.1
        (hp.1.add (measurable_const.mul hg))
      filter_upwards [C.p0_ae, (C.e_ae 0).1] with x hx he
      simp [Definitions.affineDensity, hx, he, ps, qs]
    · apply PopulationBumpedSliceOwner.representsDensity_rebase _ _ _ _ hAd'.2.2.1
        (hq.1.add (measurable_const.mul hk))
      filter_upwards [C.q0_ae, (C.e_ae 0).2] with x hx he
      simp [Definitions.affineDensity, hx, he, ps, qs]
  · intro ψ B hψ hB hBound
    dsimp only
    intro hCG hCK s hs
    have hAt := hMod ψ B hψ hB hBound hCG hCK s hs
    let φ : Z₁ → ℝ := fun z => ψ z / B
    have hφ : Measurable φ := by fun_prop
    have hφBound : ∀ z, |φ z| ≤ 1 := by
      intro z
      simpa only [φ, abs_div, abs_of_pos hB] using (div_le_one hB).2 (hBound z)
    have hsB : |s * B| ≤ A := by
      rw [abs_mul, abs_of_pos hB]
      calc
        |s| * B ≤ (B⁻¹ * rmod) * B := mul_le_mul_of_nonneg_right hs hB.le
        _ = rmod := by field_simp
        _ ≤ A := le_max_right _ _
    have hscaleG : (s * B) • ((μ₁.prod μ₂).prod μW).withDensityᵥ
        (fun x => φ x.1.1 * g x) =
        s • ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => ψ x.1.1 * g x) := by
      rw [← withDensityᵥ_smul, ← withDensityᵥ_smul]
      congr 1
      funext x
      dsimp [φ]
      field_simp [ne_of_gt hB]
    have hscaleK : (s * B) • (μ₁.prod μ₂).withDensityᵥ
        (fun x => φ x.1 * k x) =
        s • (μ₁.prod μ₂).withDensityᵥ (fun x => ψ x.1 * k x) := by
      rw [← withDensityᵥ_smul, ← withDensityᵥ_smul]
      congr 1
      funext x
      dsimp [φ]
      field_simp [ne_of_gt hB]
    have hAd := C.admissible_family (fun _ => φ) (fun _ => hφ) (fun _ => hφBound)
      (fun _ => s * B) (by intro i; simpa only [Nat.cast_one, div_one] using hsB) _ _
      (by simpa only [hModel] using hAt.2.2)
      (by simpa only [Fin.sum_univ_one, hscaleG] using hAt.1)
      (by simpa only [Fin.sum_univ_one, hscaleK] using hAt.2.1)
    have hAd' : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
        (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling)
        (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => ψ x.1.1 * g x)) s)
        (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (fun x => ψ x.1 * k x)) s)
        (Definitions.affineDensity C.p0 (fun x => ψ x.1.1 * (C.e 0).1 x) s)
        (Definitions.affineDensity C.q0 (fun x => ψ x.1 * (C.e 0).2 x) s) := by
      convert hAd using 1 <;> try exact hModel.symm
      all_goals
        funext x
        simp only [Fin.sum_univ_one, Definitions.affineDensity, φ]
        congr 1
        field_simp
    refine ⟨hAd', ?_, ?_, (hRaw _ _ _ _ hAd').1, (hRaw _ _ _ _ hAd').2.1⟩
    · apply PopulationBumpedSliceOwner.representsDensity_rebase _ _ _ _ hAd'.2.1
        (hp.1.add (measurable_const.mul ((hψ.comp measurable_fst.fst).mul hg)))
      filter_upwards [C.p0_ae, (C.e_ae 0).1] with x hx he
      simp [Definitions.affineDensity, hx, he, ps, qs]
    · apply PopulationBumpedSliceOwner.representsDensity_rebase _ _ _ _ hAd'.2.2.1
        (hq.1.add (measurable_const.mul ((hψ.comp measurable_fst).mul hk)))
      filter_upwards [C.q0_ae, (C.e_ae 0).2] with x hx he
      simp [Definitions.affineDensity, hx, he, ps, qs]
end Papers.GeneralFunctional.PhysicalSource
