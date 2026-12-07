module
public import Papers.GeneralFunctional.Helpers.Case1WeakPorts02
public import Papers.GeneralFunctional.Helpers.LawClassFrames
public import Papers.GeneralFunctional.Helpers.RadiusOrderReadings
public import Papers.GeneralFunctional.Helpers.Case1WeakPorts03
public import Papers.GeneralFunctional.Helpers.PopulationSourceContracts
public import Papers.GeneralFunctional.Helpers.PopulationAlphaClasses
public import Papers.GeneralFunctional.Helpers.PopulationCase1Geometry
public import Papers.GeneralFunctional.Helpers.PopulationCase1Errors
public import Papers.GeneralFunctional.Helpers.PopulationCase1Invariance
public import Papers.GeneralFunctional.Helpers.PopulationCase1Target
public import Papers.GeneralFunctional.Helpers.PopulationCase1Separation

/-! The Case 1 Hellinger interface uses only its original density and direction geometry. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationCase1Ports
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open Current13Case1Review Case1HellingerComponents
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ ξ : ℝ)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "p" => pChosen
local notation "q" => qChosen
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling

/-- Suppose [the anchor is in the model](hyp:_h_anchor), [the training and target sizes are direction norms](hyp:h_normG,h_normK) satisfying [bounded-modulation inequalities](hyp:h_normModG,h_normModK), [the anchor densities have the specified lower and upper bounds](hyp:h_density), [all four derivative and curvature constants are positive](hyp:hL₁,hL₂,hLχ₂,hLχ₃), [the four main directions are available](hyp:h_directions), and [their two-step rectangles are feasible](hyp:h_rectangle). For [a quantile strictly between one half and one](hyp:h_quantile), [a positive step cap](hyp:ha₀) [bounded by one and a quarter of the regularity radius, density floor and path cap](hyp:hcap), [regression and auxiliary tolerances](hyp:εγ,εα) that [vanish](hyp:_hvanish), [positive cell-pair counts](hyp:hm), [paired partitions](hyp:hB) with [the selected balance conditions](hyp:hpartition), [a step cap controlled by mixed curvature and the third derivative bound](hyp:hbalance), and [cell counts equal to the testing prescription](hyp:hsize), [at every positive sample size satisfying the Case 1 radius order, the squared Hellinger distance between the anchor joint sample law and the uniform shared-sign mixture of Case 1 alternatives is at most one quarter of the square of twice the quantile minus one](goal). -/
-- @node: lem:case1-hellinger-bound
lemma population_case1_hellinger_law
    (_h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hLχ₂ : 0 < Lχ₂) (hLχ₃ : 0 < Lχ₃)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀
      d₁ e₀ e₁ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (_hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (pChosen Phat) (qChosen Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N → SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let alternatives := fun signs =>
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      
      let prior := -- @realizes \hat\Pi(one shared uniform sign prior)
        (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure
      let μ := jointSampleLaw Phat Qhat N
      let mix := Measure.bind prior (fun signs =>
        jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)
      Causalean.Stat.hellingerSqDensity (μ + mix)
        (fun x => (μ.rnDeriv (μ + mix) x).toReal)
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  dsimp only
  intro N hN _horder
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  have hd : Integrable d ((μ₁.prod μ₂).prod μW) := (hdd.1.2.1.const_mul a).add (hdd.2.1.2.1.const_mul b)
  have he : Integrable e (μ₁.prod μ₂) := (hdd.1.2.2.2.1.const_mul a).add (hdd.2.1.2.2.2.1.const_mul b)
  have hdN : eLpNorm d ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) dd.1.1 dd.2.1 hdd.1.1 hdd.2.1.1 hdn₀.1 hdn₁.1 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.1 dd.2.1 a b x - 0) = d := by funext x; simp [Definitions.twoParameterDensity,d]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have heN : eLpNorm e ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) dd.1.2 dd.2.2 hdd.1.2.2.1 hdd.2.1.2.2.1 hdn₀.2 hdn₁.2 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.2 dd.2.2 a b x - 0) = e := by funext x; simp [Definitions.twoParameterDensity,e]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hpart : Assumptions.Case1DensityPartition μ₁ μ₂ μW (p Phat) (q Qhat) dd.1 dd.2 (B N) := ⟨(hpartition N).2.2.1,(hpartition N).2.2.2.1⟩
  have hpB := (hpart.1 (p Phat) (by simp)).2
  have hqB := (hpart.2 (q Qhat) (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2 dd.2.2 (by simp)).2 (i,false)).symm
  have hReps (signs : Fin (m N) → Bool) :
      RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 ∧
      RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
        (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
          (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 := by
    let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
    have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
      have h := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
      change ψ x^2=1 at h
      nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
    have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.1) ∧
        RawCentered μ₁ μ₂ μW (modulateRaw ψ dd.2) := by
      constructor
      · exact partition_direction_centered μ₁ μ₂ μW dd.1 (hm N) (B N) (hB N) signs
          hdd.1.2.1 hdd.1.2.2.2.1
          (hpart.1 dd.1.1 (by simp)).2 (hpart.2 dd.1.2 (by simp)).2
      · exact partition_direction_centered μ₁ μ₂ μW dd.2 (hm N) (B N) (hB N) signs
          hdd.2.1.2.1 hdd.2.1.2.2.2.1
          (hpart.1 dd.2.1 (by simp)).2 (hpart.2 dd.2.2 (by simp)).2
    have hRect := natural_case1_oriented_law_rectangle μ₁ μ₂ μW model Phat Qhat normG normK χ
      d₀ d₁ ψ ct (h_rectangle ψ hmψ hbψ).1 hCenter hI
    have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith [hcaps.2.2.2]
    have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith [hcaps.2.2.2]
    obtain ⟨R,S,hR,hS,hMem⟩ := hRect a b hs ht
    have hLawP := signedTwoParameterLaw_realizes Phat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.1).1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ dd.2).1) ct
      (fun u v hu hv => by obtain ⟨R,S,hR,_hS,_hMem⟩ := hRect u v hu hv; exact ⟨R,hR⟩) a b hs ht
    have hLawQ := signedTwoParameterLaw_realizes Qhat
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.1).2)
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ dd.2).2) ct
      (fun u v hu hv => by obtain ⟨R,S,_hR,hS,_hMem⟩ := hRect u v hu hv; exact ⟨S,hS⟩) a b hs ht
    have hEqP : (alternatives signs).1 = R := probability_eq_of_signed _ _ (hLawP.trans hR.symm)
    have hEqQ : (alternatives signs).2 = S := probability_eq_of_signed _ _ (hLawQ.trans hS.symm)
    have hPair : ((alternatives signs).1,(alternatives signs).2) ∈ model := by
      simpa only [hEqP,hEqQ] using hMem
    have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
    have hSelected : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (alternatives signs).1 (alternatives signs).2 (p (alternatives signs).1) (q (alternatives signs).2) := by
      simpa only [hModel] using feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
        (alternatives signs).1 (alternatives signs).2 (by simpa only [hModel] using hPair)
    have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
    have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
      dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
    exact ⟨natural_case1_two_parameter_density_represents _ Phat (alternatives signs).1
      (p Phat) (p (alternatives signs).1) _ _ h_density.1 hSelected.2.1
      hu₀.1.1 hu₁.1.1 hu₀.1.2.1 hu₁.1.2.1 a b hLawP,
      natural_case1_two_parameter_density_represents _ Qhat (alternatives signs).2
      (q Qhat) (q (alternatives signs).2) _ _ h_density.2.1 hSelected.2.2.1
      hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.1.2.2.2.1 hu₁.1.2.2.2.1 a b hLawQ⟩
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => (p Phat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hReps signs).1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => (q Qhat) x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hReps signs).2
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal

end Papers.GeneralFunctional.PopulationCase1Ports

namespace Papers.GeneralFunctional.PopulationCase1Ports
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
section PopulationSourcePorts
open RieszExtensionTargetBackend RieszExtensionCalculusRepair
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
    ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ : ℝ)
open Papers.GeneralFunctional.RawCommonVersionsProposal
open RawCommonVersionsProposal Case1FeasibilityComponents Case1GapComponents
open RieszExtensionTargetBackend RieszExtensionCalculusRepair
local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


/-- Assume [the anchor belongs to the model](hyp:h_anchor), [valid direction norms](hyp:h_normG,h_normK) with [bounded-modulation inequalities](hyp:h_normModG,h_normModK), [bounded anchor densities](hyp:h_density), and [a regularity neighborhood](hyp:h_neighborhood). Suppose [the nuisances have common second derivative operators](hyp:h_nuisanceC2), [bounded derivatives](hyp:h_nuisanceBounds), [quadratically bounded Taylor remainders](hyp:h_remainder), and [controlled first derivative changes](hyp:h_change), while [the target has common second derivative operators](hyp:h_targetC2) and [the specified Hessian bounds](hyp:h_hessian). With [a convex slice class](hyp:h_convex), [population conditional slice dependence](hyp:h_slice), [four main directions](hyp:h_directions), [anchor invariance on the designated axes](hyp:h_invariant), [two-step law feasibility](hyp:h_rectangle), [nonzero mixed curvature](hyp:h_mixed), and [compatible nuisance versions](hyp:h_owner), take [a positive step cap](hyp:ha₀) [bounded by one and a quarter of the regularity radius, density floor and path cap](hyp:hcap), [regression and auxiliary tolerance sequences](hyp:εγ,εα) that [vanish](hyp:hvanish), [positive cell-pair counts](hyp:hm), and [paired partitions](hyp:hB) satisfying [the selected common-frame balances](hyp:hpartition) and [the mixed-curvature step-size bound](hyp:hbalance). Then [eventually, at every index satisfying the Case 1 radius order and for every sign choice, the scaled alternative belongs to the population fitted class and both literal density distances are at most half the regularity radius](goal). -/
-- @node: lem:case1-bump-perturbations-feasible
lemma population_case1_feasible_law_forχ
    (h_anchor : (Phat, Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat
      (pChosen Phat) (qChosen Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : PopulationSourceContracts.SourceConditionalSliceDependencePopulation
      μ₁ μ₂ μW M model γClass αClass)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG
      normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : PopulationModelRestriction.SourceAnchorInvariantDirections μ₁ μ₂ μW M model
      Phat Qhat (pChosen Phat) (qChosen Qhat) γClass αClass valueγ valueα d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N → ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
        (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (pChosen Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (qChosen Qhat) ≤ ENNReal.ofReal (r / 2)  := by
  have hGeometry := population_case1_source_geometry
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (Φ := Φ) (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (χ := χ)
    h_anchor h_normG h_normK h_normModG h_normModK h_neighborhood h_convex
    h_directions h_rectangle a₀ ha₀ hcap εγ εα m hm B hB hpartition hbalance
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  suffices hFit : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N → ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
        (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N) by
    obtain ⟨N₀,hFit⟩ := hFit
    refine ⟨N₀,?_⟩
    intro N hN hOrder signs
    exact ⟨hFit N hN hOrder signs,(hGeometry N signs).2⟩
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hAnchorAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      Phat Qhat (pChosen Phat) (qChosen Qhat) := by
    simpa only [hModel] using feasibleModel_selected_admissible μ₁ μ₂ μW M
      pChosen qChosen coupling Phat Qhat (by simpa only [hModel] using h_anchor)
  have hAnchorOwner := h_owner.1 Phat Qhat _ _ hAnchorAd
  have hMargRep := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW
    Phat (pChosen Phat) hAnchorAd.2.1
  have hAnchorAC : (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hMargRep.2.2]
    exact withDensity_absolutelyContinuous _ _
  suffices hRaw : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N → ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      ∃ pRaw qRaw,
        Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pRaw qRaw ∧
        (trainingMarginal PQ.1 : Measure (Z₁ × Z₂)) ≪
          (trainingMarginal Phat : Measure (Z₁ × Z₂)) ∧
        eLpNorm (fun z => rawGamma valueγ (pChosen Phat) (qChosen Qhat) z -
          rawGamma valueγ pRaw qRaw z) 2
          (trainingMarginal PQ.1 : Measure (Z₁ × Z₂)) ≤ (εγ N : ℝ≥0∞) ∧
        eLpNorm (fun z => rawAlpha valueα (pChosen Phat) (qChosen Qhat) z -
          rawAlpha valueα pRaw qRaw z) 2
          (trainingMarginal PQ.1 : Measure (Z₁ × Z₂)) ≤ (εα N : ℝ≥0∞) by
    obtain ⟨N₀,hRaw⟩ := hRaw
    refine ⟨N₀,?_⟩
    intro N hN hOrder signs
    obtain ⟨pRaw,qRaw,hAd,hForward,hG,hA⟩ := hRaw N hN hOrder signs
    have hOwner := h_owner.1 _ _ pRaw qRaw hAd
    exact population_case1_fitted_of_versions (μ₁.prod μ₂) model γClass αClass
      Phat _ Qhat _ _ _ _ _ (εγ N) (εα N) hAd.1
      (hForward.trans hAnchorAC) hForward hAnchorOwner.1 hOwner.1
      hAnchorOwner.2.1 hOwner.2.1 hG hA
  classical
  let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
    normG normK d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
  let c := ct / 4
  let aSmall := min a₀ (ct / 16)
  let ddC := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have haSmall : 0 < aSmall := lt_min ha₀ (div_pos hct (by norm_num))
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by
    simpa only [le_min_iff] using hcap
  have hsmall : aSmall ≤ a₀ := min_le_left _ _
  have hsmallct : 4 * aSmall ≤ c := by
    dsimp [aSmall,c]
    linarith [min_le_right a₀ (ct/16)]
  have hAE₀ : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d₀.2 := by simpa [mainFourDirections] using C.e_ae 0
  have hAE₁ : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] d₁.2 := by simpa [mainFourDirections] using C.e_ae 1
  have hOriented := orientedCase1Directions_congr_ae μ₁ μ₂ μW normG normK Phat Qhat χ
    d₀ d₁ (C.e 0) (C.e 1) hAE₀.1 hAE₀.2 hAE₁.1 hAE₁.2
  have hIeq : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddC.1 ddC.2 = I :=
    targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 ddC.1 ddC.2
      hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16 * (Lχ₃ + 1) := by
      have := h_neighborhood.2.2.2.2.2
      positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  have hDirSel : Assumptions.MainDirectionsAt μ₁ μ₂ μW
      (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) Phat Qhat pChosen qChosen
      normG normK d₀ d₁ e₀ e₁ ct := by simpa only [hModel] using h_directions
  have hRectSel : LawTwoStepFeasibility μ₁ μ₂ μW
      (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) Phat Qhat d₀ d₁ e₀ e₁ ct := by
    simpa only [hModel] using h_rectangle
  have hMemSel : (Phat,Qhat) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using h_anchor
  have hDirsC : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK (C.e 0) (C.e 1) (C.e 2) (C.e 3) c := by
    simpa only [C, c, LawClassFrames.lawCommonMainLawPresentation, hModel] using
      commonMain_directions μ₁ μ₂ μW M pChosen qChosen coupling
      Phat Qhat normG normK d₀ d₁ e₀ e₁ ct h_convex.1 hMemSel hDirSel hRectSel
  have hRectsC : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0
      (C.e 0) (C.e 1) (C.e 2) (C.e 3) c := by
    simpa only [C, c, LawClassFrames.lawCommonMainLawPresentation, hModel] using
      commonMain_rectangles μ₁ μ₂ μW M pChosen qChosen coupling
      Phat Qhat normG normK d₀ d₁ e₀ e₁ ct h_convex.1 hMemSel hDirSel hRectSel
  have hAdC : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0 := by
    simpa only [hModel] using C.anchor_admissible
  have hDensityC := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (pChosen Phat) C.p0 (qChosen Qhat) C.q0 b₀ b₁ h_density
    hAdC.2.1 hAdC.2.2.1 C.p0_ae C.q0_ae
  have hC2C := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (pChosen Phat) C.p0 (qChosen Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα)
    h_nuisanceC2.1
  have hBoundsC := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (pChosen Phat) C.p0 (qChosen Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂)
    h_nuisanceBounds
  have hTaylorC := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₂ hcc
    (Eq.mpr (nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model
      (pChosen Phat) C.p0 (qChosen Qhat) C.q0 r C.p0_ae C.q0_ae
      normG normK Phat valueγ valueα ct L₂)
      h_remainder)
  have hμν := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μ₁.prod μ₂) μW Phat (pChosen Phat) h_density.1
    (h_density.2.2.2.2.1.mono fun _ h => lt_of_lt_of_le h_density.2.2.1 h.1)
  have hInvPop := PopulationModelRestriction.sourceAnchorInvariantDirections_to_population
    μ₁ μ₂ μW M model Phat Qhat (pChosen Phat) (qChosen Qhat)
    γClass αClass valueγ valueα d₀ e₀ ct hμν h_invariant
  have hClassC (t : ℝ) (ht : |t| ≤ c) :
      γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ
        (C.e 0).1) t) = γClass Phat := by
    rw [WithDensityᵥEq.congr_ae hAE₀.1]
    exact (hInvPop t (ht.trans hcc)).1
  have hOrigC := (LawInvariantComponents.original_rectangles μ₁ μ₂ μW M model
    Phat Qhat pChosen qChosen C.p0 C.q0 normG normK (C.e 0) (C.e 1) (C.e 2) (C.e 3)
    c hDirsC hRectsC).1
  have hddC := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK
    Phat Qhat χ (C.e 0) (C.e 1) (hDirsC.2 _ (by simp)).1 (hDirsC.2 _ (by simp)).1
  have hBaseOwner := h_owner.1 Phat Qhat C.p0 C.q0 hAdC
  have hBaseG : rawGamma valueγ (pChosen Phat) (qChosen Qhat) =ᵐ[μ₁.prod μ₂]
      rawGamma valueγ C.p0 C.q0 :=
    selectedVersions_ae_eq (γClass Phat) _ _ hAnchorOwner.1 hBaseOwner.1
  have hBaseA : rawAlpha valueα (pChosen Phat) (qChosen Qhat) =ᵐ[
      (trainingMarginal Phat : Measure (Z₁ × Z₂))] rawAlpha valueα C.p0 C.q0 :=
    selectedVersions_ae_eq (αClass Phat Qhat) _ _ hAnchorOwner.2.1 hBaseOwner.2.1
  have hCapEq := case1Scales_eventually_cap_eq εγ εα L₁ L₂ Lχ₂ I aSmall a₀
    haSmall ha₀ hvanish.2
  obtain ⟨N₀,hCapEq⟩ := Filter.eventually_atTop.mp hCapEq
  refine ⟨N₀,?_⟩
  intro N hN _hOrder signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I aSmall
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I aSmall
    h_neighborhood.2.2.1 h_neighborhood.2.2.2.1 h_neighborhood.2.2.2.2.1 hI haSmall
  have ha : |ab.1| ≤ c := by rw [abs_of_nonneg hSc.1]; linarith [hSc.2.2.2.1]
  have hb : |ab.2| ≤ c := by rw [abs_of_nonneg hSc.2.1]; linarith [hSc.2.2.1,hSc.2.2.2.1]
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have h := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z ^ 2 = 1 at h
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0
      (modulateRaw ψ ddC.1) (modulateRaw ψ ddC.2) c c := by
    apply (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0 normG normK χ
      (C.e 0) (C.e 1) c Lχ₃ aSmall h_neighborhood.2.2.2.2.2 haSmall
      ?_ (fun ψ hm hb => (hRectsC ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
    rw [hIeq]
    exact hsmall.trans hbalance
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK ddC.1 hddC.1 hddC.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK
    h_normModG h_normModK ddC.2 hddC.2.1 hddC.2.2.2 ψ hmψ hbψ
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddC.1 ddC.2 ψ ab.1 ab.2
  have hAlt := rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat
    C.p0 C.q0 ddC.1 ddC.2 ψ c hRect ab.1 ab.2 ha hb
  have hInv := population_case1_gamma_axis_invariance μ₁ μ₂ μW M model Phat Qhat
    C.p0 C.q0 γClass valueγ (fun R S f g hAd => (h_owner.1 R S f g hAd).1)
    hAdC normG normK (C.e 0) (C.e 1) c hOrigC hClassC
    (trainingMarginal Phat : Measure (Z₁ × Z₂)) hAnchorAC (hm N) (B N) (hB N) signs ab.1 ha
  have hErrors := population_case1_rectangle_candidate_errors μ₁ μ₂ μW M model Phat
    C.p0 C.q0 normG normK r c L₁ L₂ valueγ valueα Qhat hC2C hBoundsC hTaylorC
    hAnchorAC h_neighborhood.2.2.1 h_neighborhood.2.2.2.1
    (modulateRaw ψ ddC.1) (modulateRaw ψ ddC.2) hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₀.2.1 hu₁.2.1 aSmall b₀ Lχ₂ I haSmall h_density.2.2.1
    (hsmall.trans hcaps.1) (by linarith [hcaps.2.1]) hsmallct
    (by linarith [hcaps.2.2.1]) h_neighborhood.2.2.2.2.1 hI hRect
    hAdC.2.1 (hDensityC.2.2.2.2.1.mono fun _ h => h.1) (εγ N) (εα N) PQ.1 hAlt.2.1 hInv
  have hDistance := two_parameter_distance ((μ₁.prod μ₂).prod μW) C.p0
    (modulateRaw ψ ddC.1).1 (modulateRaw ψ ddC.2).1 hu₀.1.1 hu₁.1.1
    hu₀.2.2.1 hu₁.2.2.1 ab.1 ab.2
  have hSmall : densityDistance ((μ₁.prod μ₂).prod μW)
      (Definitions.twoParameterDensity C.p0 (modulateRaw ψ ddC.1).1
        (modulateRaw ψ ddC.2).1 ab.1 ab.2) C.p0 ≤ ENNReal.ofReal b₀ := by
    apply hDistance.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg hSc.1,abs_of_nonneg hSc.2.1]
    linarith [hSc.2.2.1,hSc.2.2.2.1,hcaps.2.2.1]
  have hDom := training_marginal_domination Phat PQ.1
    (measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 C.p0 _
      hAdC.2.1 hAlt.2.1 b₀ h_density.2.2.1
      (hDensityC.2.2.2.2.1.mono fun _ h => h.1) hSmall)
  have hForward : (trainingMarginal PQ.1 : Measure (Z₁ × Z₂)) ≪
      (trainingMarginal Phat : Measure (Z₁ × Z₂)) :=
    Measure.absolutelyContinuous_of_le_smul hDom
  have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ddC.1 ddC.2
    hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2 ψ ab.1 ab.2
  dsimp only
  rw [← hCapEq N hN]
  change ∃ pRaw qRaw, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
    (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2).1
    (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2).2 pRaw qRaw ∧ _
  rw [← hLaws]
  refine ⟨_,_,hAlt,hForward,?_,?_⟩
  · apply (eLpNorm_congr_ae ?_).trans_le ((eLpNorm_sub_comm _ _ _ _).trans_le hErrors.1)
    filter_upwards [hBaseG.filter_mono (hForward.trans hAnchorAC).ae_le] with z hz
    rw [hz]
    rfl
  · apply (eLpNorm_congr_ae ?_).trans_le ((eLpNorm_sub_comm _ _ _ _).trans_le hErrors.2)
    filter_upwards [hBaseA.filter_mono hForward.ae_le] with z hz
    rw [hz]
    rfl

/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), an [admissible slice class](hyp:M), a [coupling condition on law pairs](hyp:coupling), a [reference regression family](hyp:γClass), a [moment function](hyp:moment) on a [domain of functions](hyp:H), [certified continuous integrated-moment extensions at every model pair](hyp:extensions), and [fallback values](hyp:outside), the [Case 1 target](goal) at a [training law](hyp:R) and a [target law](hyp:S) first [decides whether the pair belongs to the model](step:1) and [whether its regression is square integrable under its training marginal](step:2), then [evaluates the certified extension at that regression when both conditions hold, and uses the fallback value otherwise](step:3). -/
noncomputable def case1Target
    (moment : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (H : Set (Z₁ × Z₂ → ℝ))
    (extensions : ∀ R S, (R, S) ∈ model →
      ∃ L : StrongDual ℝ (PopulationL2 R),
        RieszMomentComponents.IsTargetMomentExtension R S moment H L)
    (outside : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂)) : ℝ :=
  letI : Decidable ((R, S) ∈ model) := Classical.propDecidable _
  letI : Decidable (MemLp (γClass R : Z₁ × Z₂ → ℝ) 2
    (trainingMarginal R : Measure (Z₁ × Z₂))) := Classical.propDecidable _
  if hModel : (R, S) ∈ model then
    if hγ : MemLp (γClass R : Z₁ × Z₂ → ℝ) 2 (trainingMarginal R : Measure (Z₁ × Z₂)) then
      RieszExtensionSourceBindings.SourceExtendedCsTargetAtGamma R S moment H
        (fun T => (γClass T : Z₁ × Z₂ → ℝ)) (extensions R S hModel) hγ
    else outside R S
  else outside R S

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
/-- Given [certified continuous integrated-moment extensions at every model law pair](hyp:extensions), if [the anchor regression is square integrable under the anchor training marginal](hyp:hStart) and [the regression equals its anchor almost everywhere under each first-axis training marginal throughout the dominated law rectangle](hyp:hInv), then [the Case 1 target along that entire axis equals a single affine function of time](goal). -/
-- @node: population_case1_target_axis_affine
lemma population_case1_target_axis_affine
    (moment : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (H : Set (Z₁ × Z₂ → ℝ))
    (extensions : ∀ R S, (R, S) ∈ model →
      ∃ L : StrongDual ℝ (PopulationL2 R),
        RieszMomentComponents.IsTargetMomentExtension R S moment H L)
    (outside : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (R : LocalRieszLawRectangle (μ₁.prod μ₂) model Phat Qhat)
    (hStart : MemLp (γClass Phat : Z₁ × Z₂ → ℝ) 2
      (trainingMarginal Phat : Measure (Z₁ × Z₂)))
    (hInv : ∀ s : ℝ, |s| ≤ R.a →
      (γClass (R.Ppath s 0) : Z₁ × Z₂ → ℝ) =ᵐ[
        (trainingMarginal (R.Ppath s 0) : Measure (Z₁ × Z₂))]
          (γClass Phat : Z₁ × Z₂ → ℝ)) :
    ∃ A B : ℝ, ∀ (s : ℝ), |s| ≤ R.a →
      case1Target μ₁ μ₂ μW M coupling γClass moment H extensions outside
        (R.Ppath s 0) (R.Qpath s 0) = A * s + B := by
  obtain ⟨A, B, hAffine⟩ := population_case1_extension_axis_affine
    (μ₁.prod μ₂) model Phat Qhat R H moment extensions
    (fun T => (γClass T : Z₁ × Z₂ → ℝ)) hStart hInv
  refine ⟨A, B, ?_⟩
  intro s hs
  have hz : |(0 : ℝ)| ≤ R.b := by simpa using R.positive_b.le
  obtain ⟨c, hc, hBound⟩ := R.population_domination s 0 hs hz
  have hLocal := hStart.of_measure_le_smul hc hBound
  have hγ : MemLp (γClass (R.Ppath s 0) : Z₁ × Z₂ → ℝ) 2
      (trainingMarginal (R.Ppath s 0) : Measure (Z₁ × Z₂)) :=
    (memLp_congr_ae (hInv s hs)).mpr hLocal
  have hModel := R.in_model s 0 hs hz
  simpa only [case1Target, dif_pos hModel, dif_pos hγ] using hAffine s hs hγ

/-- Given [certified continuous integrated-moment extensions at every model law pair](hyp:extensions), [whenever the anchor is in the model, the direction sizes are norms satisfying bounded-modulation inequalities, and the regularity neighborhood conditions hold, assume common second nuisance derivative operators, bounded nuisance derivatives, quadratic Taylor remainder bounds, controlled first derivative changes, common second target derivative operators, Hessian bounds, a convex slice class, population conditional slice dependence, a slice-integral target representation, and differentiation under that integral. With four main directions, anchor-invariant designated axes, feasible two-step rectangles, nonzero mixed curvature, and compatible nuisance versions, take a positive step cap bounded by one and a quarter of the regularity radius, density floor and path cap, regression and auxiliary tolerance sequences that vanish, positive cell-pair counts, and paired partitions with the selected common-frame balances and the mixed-curvature step-size bound; then eventually, at every index satisfying the Case 1 radius order and for every sign choice, the Case 1 target increase is at least one quarter of the oriented mixed curvature times the product of the two Case 1 scales](goal). -/
-- @node: lem:case1-functional-value-gap
lemma population_case1_gap_law_forχ
    (moment : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (H : Set (Z₁ × Z₂ → ℝ))
    (extensions : ∀ R S, (R, S) ∈ model →
    ∃ L : StrongDual ℝ (PopulationL2 R),
      RieszMomentComponents.IsTargetMomentExtension R S moment H L)
    (outside : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ) :
    let χ := case1Target μ₁ μ₂ μW M coupling γClass moment H extensions outside;
    ∀
    (h_anchor : (Phat, Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen
      Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat)
      (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen
      Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : PopulationSourceContracts.SourceConditionalSliceDependencePopulation
      μ₁ μ₂ μW M model γClass αClass)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat)
      (qChosen Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG
      normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : PopulationModelRestriction.SourceAnchorInvariantDirections μ₁ μ₂ μW M model
      Phat Qhat (pChosen Phat) (qChosen Qhat) γClass αClass valueγ valueα d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition :
      let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK
        d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle;
      ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1);
        Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁;
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2;
      a₀ ≤ I / (16 * (Lχ₃ + 1))),
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁;
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2;
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N → ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs;
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀;
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2;
      χ PQ.1 PQ.2 - χ Phat Qhat ≥
        I * ab.1 * ab.2 / 4 := by
  classical
  dsimp only
  intro h_anchor h_normG h_normK h_normModG h_normModK h_neighborhood
    h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian
    h_convex h_slice h_representation h_dominated h_directions h_invariant
    h_rectangle h_mixed h_owner a₀ ha₀ hcap εγ εα hvanish m hm B hB hpartition hbalance
  let χ := case1Target μ₁ μ₂ μW M coupling γClass moment H extensions outside
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat
    normG normK d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle
  let c := ct / 4
  let aSmall := min a₀ (ct / 16)
  let ddC := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1)
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have haSmall : 0 < aSmall := lt_min ha₀ (div_pos hct (by norm_num))
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by
    simpa only [le_min_iff] using hcap
  have hsmall : aSmall ≤ a₀ := min_le_left _ _
  have hsmallct : 4 * aSmall ≤ c := by
    dsimp [aSmall,c]
    linarith [min_le_right a₀ (ct/16)]
  have hAE₀ : (C.e 0).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1 ∧
      (C.e 0).2 =ᵐ[μ₁.prod μ₂] d₀.2 := by simpa [mainFourDirections] using C.e_ae 0
  have hAE₁ : (C.e 1).1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1 ∧
      (C.e 1).2 =ᵐ[μ₁.prod μ₂] d₁.2 := by simpa [mainFourDirections] using C.e_ae 1
  have hOriented := orientedCase1Directions_congr_ae μ₁ μ₂ μW normG normK Phat Qhat χ
    d₀ d₁ (C.e 0) (C.e 1) hAE₀.1 hAE₀.2 hAE₁.1 hAE₁.2
  have hIeq : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddC.1 ddC.2 = I :=
    targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 ddC.1 ddC.2
      hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16 * (Lχ₃ + 1) := by
      have := h_neighborhood.2.2.2.2.2
      positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  have hDirSel : Assumptions.MainDirectionsAt μ₁ μ₂ μW
      (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) Phat Qhat pChosen qChosen
      normG normK d₀ d₁ e₀ e₁ ct := by simpa only [hModel] using h_directions
  have hRectSel : LawTwoStepFeasibility μ₁ μ₂ μW
      (feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling) Phat Qhat d₀ d₁ e₀ e₁ ct := by
    simpa only [hModel] using h_rectangle
  have hMemSel : (Phat,Qhat) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
    simpa only [hModel] using h_anchor
  have hDirsC : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK (C.e 0) (C.e 1) (C.e 2) (C.e 3) c := by
    simpa only [C, c, LawClassFrames.lawCommonMainLawPresentation, hModel] using
      commonMain_directions μ₁ μ₂ μW M pChosen qChosen coupling
      Phat Qhat normG normK d₀ d₁ e₀ e₁ ct h_convex.1 hMemSel hDirSel hRectSel
  have hRectsC : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0
      (C.e 0) (C.e 1) (C.e 2) (C.e 3) c := by
    simpa only [C, c, LawClassFrames.lawCommonMainLawPresentation, hModel] using
      commonMain_rectangles μ₁ μ₂ μW M pChosen qChosen coupling
      Phat Qhat normG normK d₀ d₁ e₀ e₁ ct h_convex.1 hMemSel hDirSel hRectSel
  have hAdC : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0 := by
    simpa only [hModel] using C.anchor_admissible
  have hMargRep := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW
    Phat C.p0 hAdC.2.1
  have hAnchorAC : (trainingMarginal Phat : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hMargRep.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hStart := population_case1_anchor_gamma_memLp μ₁ μ₂ μW M model
    Phat Qhat (pChosen Phat) (qChosen Qhat) γClass valueγ d₀ ct hct.le hAnchorAC h_invariant.1
  have hClassC (t : ℝ) (ht : |t| ≤ c) :
      (γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ
        (C.e 0).1) t) : Z₁ × Z₂ → ℝ) =ᵐ[
          (trainingMarginal Phat : Measure (Z₁ × Z₂))] (γClass Phat : Z₁ × Z₂ → ℝ) := by
    rw [WithDensityᵥEq.congr_ae hAE₀.1]
    exact PopulationModelRestriction.anchorInvariantPath_ae μ₁ μ₂ μW M model
      Phat Qhat (pChosen Phat) (qChosen Qhat) (fun _ => μ₁.prod μ₂)
      (fun R _ => γClass R) (fun z f _ => valueγ z f) d₀ ct h_invariant.1
      t (ht.trans hcc) (trainingMarginal Phat : Measure (Z₁ × Z₂))
      Measure.AbsolutelyContinuous.rfl hAnchorAC hAnchorAC
  have hOrigC := (LawInvariantComponents.original_rectangles μ₁ μ₂ μW M model
    Phat Qhat pChosen qChosen C.p0 C.q0 normG normK (C.e 0) (C.e 1) (C.e 2) (C.e 3)
    c hDirsC hRectsC).1
  have hTargetC := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (pChosen Phat) C.p0 (qChosen Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ) h_targetC2.1
  have hHessianC := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct χ Lχ₂ Lχ₃ hcc
    (Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
      (pChosen Phat) C.p0 (qChosen Qhat) C.q0 r C.p0_ae C.q0_ae
      normG normK χ ct Lχ₂ Lχ₃) h_hessian)
  have hDominatedC := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (pChosen Phat) C.p0 (qChosen Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Φ) h_dominated
  have hBalanceC : aSmall ≤ targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddC.1 ddC.2 /
      (16 * (Lχ₃ + 1)) := by rw [hIeq]; exact hsmall.trans hbalance
  have hGap := population_case1_gap_of_axis_affine μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0
    normG normK χ Φ (C.e 0) (C.e 1) r c L₁ L₂ Lχ₂ Lχ₃ h_normG h_normK
    h_normModG h_normModK ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
    hTargetC hHessianC h_representation hDominatedC
    (hDirsC.2 _ (by simp)).1 (hDirsC.2 _ (by simp)).1
    ⟨(hDirsC.2 _ (by simp)).2.density.1,(hDirsC.2 _ (by simp)).2.density.2.1⟩
    ⟨(hDirsC.2 _ (by simp)).2.density.1,(hDirsC.2 _ (by simp)).2.density.2.1⟩
    (fun ψ hm hb => (hRectsC ψ hm hb).1) aSmall haSmall
    ⟨by linarith [hcaps.2.1],hsmallct⟩ εγ εα m hm B hB hpartition hBalanceC ?_
  · have hCapEq := case1Scales_eventually_cap_eq εγ εα L₁ L₂ Lχ₂ I aSmall a₀
      haSmall ha₀ hvanish.2
    obtain ⟨N₀,hCapEq⟩ := Filter.eventually_atTop.mp hCapEq
    refine ⟨N₀,?_⟩
    intro N hN _hOrder signs
    have h := hGap N signs
    change χ (rawAlternativeLaws μ₁ μ₂ μW Phat Qhat ddC.1 ddC.2 _
      (Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂
        (targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddC.1 ddC.2) aSmall).1
      (Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂
        (targetSecondRaw μ₁ μ₂ μW Phat Qhat χ ddC.1 ddC.2) aSmall).2).1 _ - _ ≥ _ at h
    rw [hIeq,hCapEq N hN] at h
    have hLaws := rawAlternativeLaws_congr_ae μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ddC.1 ddC.2
      hOriented.1 hOriented.2.1 hOriented.2.2.1 hOriented.2.2.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs)
      (Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀).1
      (Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀).2
    rw [hLaws] at h
    exact h
  · intro N signs
    let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
    have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0
        (modulateRaw ψ ddC.1) (modulateRaw ψ ddC.2) c c :=
      (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0 normG normK χ
        (C.e 0) (C.e 1) c Lχ₃ aSmall h_neighborhood.2.2.2.2.2 haSmall
        hBalanceC (fun ψ hm hb => (hRectsC ψ hm hb).1)
        Φ (hm N) (B N) (hB N) (hpartition N) signs).2
    let R := population_case1_target_rectangle μ₁ μ₂ μW M model Phat Qhat
      C.p0 C.q0 hAdC (modulateRaw ψ ddC.1) (modulateRaw ψ ddC.2) c hc hRect
    have hInv (s : ℝ) (hs : |s| ≤ R.a) :
        (γClass (R.Ppath s 0) : Z₁ × Z₂ → ℝ) =ᵐ[
          (trainingMarginal (R.Ppath s 0) : Measure (Z₁ × Z₂))]
            (γClass Phat : Z₁ × Z₂ → ℝ) := by
      have hs' : |s| ≤ c := hs
      obtain ⟨D,hD,hDom⟩ := R.population_domination s 0 hs (by simpa using R.positive_b.le)
      have hForward : (trainingMarginal (R.Ppath s 0) : Measure (Z₁ × Z₂)) ≪
          (trainingMarginal Phat : Measure (Z₁ × Z₂)) :=
        Measure.absolutelyContinuous_of_le_smul hDom
      have hRaw := population_case1_gamma_axis_invariance_anchor μ₁ μ₂ μW M model
        Phat Qhat C.p0 C.q0 γClass valueγ (fun T U f g hAd => (h_owner.1 T U f g hAd).1)
        hAdC normG normK (C.e 0) (C.e 1) c hOrigC
        (trainingMarginal Phat : Measure (Z₁ × Z₂)) hAnchorAC hClassC
        (hm N) (B N) (hB N) signs s hs'
      have hAtAd := LawInvariantComponents.first_axis_admissible μ₁ μ₂ μW M model
        Phat Qhat C.p0 C.q0 (modulateRaw ψ ddC.1) (modulateRaw ψ ddC.2) c hRect s hs'
      have hAt := (h_owner.1 _ _ _ _ hAtAd).1
      have hBase := (h_owner.1 _ _ _ _ hAdC).1
      have hAtEq := (selectedVersion_ae_eq _ _ hAt).symm.filter_mono
        (hForward.trans hAnchorAC).ae_le
      have hBaseEq := (selectedVersion_ae_eq _ _ hBase).filter_mono
        (hForward.trans hAnchorAC).ae_le
      have hEq := hAtEq.trans ((hRaw.filter_mono hForward.ae_le).trans hBaseEq)
      simpa only [R,population_case1_target_rectangle,signedTwoParameterLaw,
        signedPathLaw_time_zero] using hEq
    obtain ⟨A,D,hAffine⟩ := population_case1_target_axis_affine μ₁ μ₂ μW M coupling
      Phat Qhat γClass moment H extensions outside R hStart hInv
    refine ⟨A,D,?_⟩
    intro t ht
    have ht' : |t| ≤ R.a := by
      change |t| ≤ c
      exact ht.trans (by linarith [hsmallct])
    simpa only [R,population_case1_target_rectangle,signedTwoParameterLaw,
      signedPathLaw_time_zero] using hAffine t ht'

end PopulationSourcePorts

end Papers.GeneralFunctional.PopulationCase1Ports
