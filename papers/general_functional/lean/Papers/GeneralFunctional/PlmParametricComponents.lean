module
public import Papers.GeneralFunctional.PlmProductComponents
public import Papers.GeneralFunctional.ParametricPathComponents
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PlmParametricComponents
open PlmLawComponents PlmNonlinearComponents

/-- Assume [the function `p` of type `(X × Bool) × Bool → ℝ`](hyp:p); [the evaluation point `o`](hyp:o). Then [Defines the original signed treatment-outcome interaction with the fixed anchor conditional treatment variance](goal). -/
noncomputable def interactionProfile {X : Type*} (p : (X × Bool) × Bool → ℝ) (o : (X × Bool) × Bool) : ℝ :=
  (if o.1.2 then (1 : ℝ) else -1)*(if o.2 then (1 : ℝ) else -1)*binaryPropensity p o.1.1*(1-binaryPropensity p o.1.1)

/-- For [the function `p` with input and output type `(X × Bool) × Bool → ℝ`](hyp:p); [the real parameter `t`](hyp:t); [the parameter `o` in `(X × Bool) × Bool`](hyp:o), [Defines the original affine density perturbation in the interaction direction](goal). -/
noncomputable def interactionDensity {X : Type*} (p : (X × Bool) × Bool → ℝ) (t : ℝ) (o : (X × Bool) × Bool) : ℝ :=
  p o+t*interactionProfile p o

/-- With [measurability of `p`](hyp:hp), [The original signed interaction profile is measurable for every measurable anchor density](goal). -/
lemma interaction_measurable {X : Type*} [MeasurableSpace X] (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) :
    Measurable (interactionProfile p) := by
  have hb : Measurable (fun d : Bool => if d then (1 : ℝ) else -1) := measurable_of_countable _
  have hg : Measurable (fun o : (X × Bool) × Bool => binaryPropensity p o.1.1) :=
    (raw_means_measurable p hp).1.comp (measurable_fst.comp measurable_fst)
  exact (((hb.comp (measurable_snd.comp measurable_fst)).mul (hb.comp measurable_snd)).mul hg).mul (measurable_const.sub hg)

/-- [The interaction density preserves the exact raw covariate mass for every signed time](goal). -/
lemma covariate_mass_preserved {X : Type*} (p : (X × Bool) × Bool → ℝ) (t : ℝ) (x : X) :
    binaryCovariateMass (interactionDensity p t) x=binaryCovariateMass p x := by
  simp [binaryCovariateMass,binaryTreatmentMass,interactionDensity,interactionProfile]
  ring

/-- [The interaction density preserves both raw treatment marginal masses pointwise](goal). -/
lemma treatment_mass_preserved {X : Type*} (p : (X × Bool) × Bool → ℝ) (t : ℝ) (x : X) (d : Bool) :
    binaryTreatmentMass (interactionDensity p t) x d=binaryTreatmentMass p x d := by
  cases d <;>simp [binaryTreatmentMass,interactionDensity,interactionProfile] <;>ring

/-- [The interaction density preserves the raw outcome marginal mass pointwise](goal). -/
lemma outcome_mass_preserved {X : Type*} (p : (X × Bool) × Bool → ℝ) (t : ℝ) (x : X) :
    interactionDensity p t ((x,false),true)+interactionDensity p t ((x,true),true)=p ((x,false),true)+p ((x,true),true) := by
  simp [interactionDensity,interactionProfile]
  ring

/-- [Both raw nuisance means are exactly unchanged as functions,including the zero-mass branch](goal). -/
lemma means_preserved {X : Type*} (p : (X × Bool) × Bool → ℝ) (t : ℝ) :
    binaryPropensity (interactionDensity p t)=binaryPropensity p ∧ rawOutcomeMean (interactionDensity p t)=rawOutcomeMean p := by
  constructor
  · funext x
    rw [binaryPropensity,treatment_mass_preserved,covariate_mass_preserved]
    rfl
  · funext x
    rw [rawOutcomeMean,outcome_mass_preserved,covariate_mass_preserved]
    rfl

/-- Assume [the equality `p ((x, true), true) = binaryPropensity p x * (PlmLawComponents.rawOutcomeMean p x + θ * (1 - binaryPropensity p x))`](hyp:hFactor). Then [The source scalar cell factorization is preserved with slope shifted by the same scalar time](goal).

In notation: `PlmParametricComponents.interactionDensity p t ((x, true), true) = binaryPropensity (PlmParametricComponents.interactionDensity p t) x * (PlmLawComponents.rawOutcomeMean (PlmParametricComponents.interactionDensity p t) x + (θ + t) * (1 - binaryPropensity (PlmParametricComponents.interactionDensity p t) x))`. -/
lemma factorization_preserved {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ t : ℝ) (x : X)
    (hFactor : p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))) :
    interactionDensity p t ((x,true),true)=binaryPropensity (interactionDensity p t) x*
      (rawOutcomeMean (interactionDensity p t) x+(θ+t)*(1-binaryPropensity (interactionDensity p t) x)) := by
  rw [(means_preserved p t).1,(means_preserved p t).2]
  simp only [interactionDensity,interactionProfile,↓reduceIte,one_mul]
  rw [hFactor]
  ring

/-- Assume [`binaryPropensity p x` is nonnegative and `binaryPropensity p x` is at most `1`](hyp:hg). Then [The interaction profile is bounded by one quarter on every normalized nonnegative anchor fiber](goal). -/
lemma interaction_pointwise_bound {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X)
    (hg : 0 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1) (d y : Bool) :
    |interactionProfile p ((x,d),y)| ≤ 1/4 := by
  have hV : 0 ≤ binaryPropensity p x*(1-binaryPropensity p x) := mul_nonneg hg.1 (by linarith [hg.2])
  have hBound : binaryPropensity p x*(1-binaryPropensity p x) ≤ 1/4 := by nlinarith [sq_nonneg (binaryPropensity p x-1/2)]
  cases d <;>cases y <;>simpa [interactionProfile,abs_mul,abs_of_nonneg hV] using hBound

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference ↑PX) Phat p`)](hyp:hp); [the equality `Phat.map ⋯ = PX`](hyp:hX). Then [Derives almost-everywhere profile bounds and genuine first and second moment integrability under the original reference](goal).

In notation: `(∀ᵐ (o : (X × Bool) × Bool) ∂binaryReference ↑PX, |PlmParametricComponents.interactionProfile p o| ≤ 1 / 4) ∧ Integrable (PlmParametricComponents.interactionProfile p) (binaryReference ↑PX) ∧ Integrable (fun o => PlmParametricComponents.interactionProfile p o ^ 2) (binaryReference ↑PX)`. -/
lemma interaction_bounds {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    (∀ᵐ o ∂binaryReference (PX : Measure X),|interactionProfile p o| ≤ 1/4) ∧
      Integrable (interactionProfile p) (binaryReference (PX : Measure X)) ∧
      Integrable (fun o => (interactionProfile p o)^2) (binaryReference (PX : Measure X)) := by
  let μ := binaryReference (PX : Measure X)
  let : IsFiniteMeasure μ := by dsimp only [μ,binaryReference];infer_instance
  have hRange := raw_means_range_ae PX Phat p hp hX
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := (PX : Measure X).prod (Measure.count : Measure Bool)) (ν := (Measure.count : Measure Bool))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (PX : Measure X)) (ν := (Measure.count : Measure Bool))).ae hRange)
  have hBound : ∀ᵐ o ∂μ,|interactionProfile p o| ≤ 1/4 := hLift.mono fun o ho => interaction_pointwise_bound p o.1.1 ho.1 o.1.2 o.2
  have hMeas := interaction_measurable p hp.1
  have hInt : Integrable (interactionProfile p) μ := Integrable.of_bound hMeas.aestronglyMeasurable (1/4)
    (hBound.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  have hTop : eLpNorm (interactionProfile p) ⊤ μ ≤ ENNReal.ofReal (1/4 : ℝ) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (hBound.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  exact ⟨hBound,hInt,ParametricPathComponents.bounded_direction_square_integrable μ _ hMeas
    (hTop.trans_lt (ENNReal.ofReal_lt_top))⟩

/-- Assume [`p` represents the density of `Phat` relative to `(binaryReference (PX : Measure X))`](hyp:hp); [`Phat.map (measurable_fst.comp measurable_fst).aemeasurable` equals `PX`](hyp:hX); [`l` is positive and `l` is at most `U` and for almost every `o ∂binaryReference (PX : Measure X)`, `l` is at most `p o` and `p o` is at most `U`](hyp:hBox); [`|t|` is at most `parameterCap l r`](hyp:ht). Then [Every admitted signed interaction time preserves the original local density box and original density distance radius](goal). -/
lemma density_bounds {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (l U r : ℝ) (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure X),l ≤ p o ∧ p o ≤ U)
    (t : ℝ) (ht : |t| ≤ parameterCap l r) :
    ∀ᵐ o ∂binaryReference (PX : Measure X),l/2 ≤ interactionDensity p t o ∧ interactionDensity p t o ≤ 2*U ∧
      |interactionDensity p t o-p o| ≤ r := by
  have hL : parameterCap l r ≤ l/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hR : parameterCap l r ≤ r/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hCap : 0 ≤ parameterCap l r := (abs_nonneg t).trans ht
  filter_upwards [(interaction_bounds PX Phat p hp hX).1,hBox.2.2] with o ho hpo
  have hDiff : interactionDensity p t o-p o=t*interactionProfile p o := by dsimp only [interactionDensity];ring
  have hBound : |interactionDensity p t o-p o| ≤ parameterCap l r/4 := by
    rw [hDiff,abs_mul]
    exact (mul_le_mul ht ho (abs_nonneg _) hCap).trans_eq (by ring)
  have hAbs := abs_le.mp hBound
  exact ⟨by linarith [hpo.1,hBox.1],by linarith [hpo.2,hBox.1,hBox.2.1],by linarith⟩

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p`](hyp:hp), and [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (interactionDensity p t)`](hyp:hRep), and [the identity `P.map (measurable_fst.comp measurable_fst).aemeasurable=PX`](hyp:hPX). Then [Both original selected nuisance errors are exactly zero in the actual candidate-law L2 norms](goal).

The conclusion in notation is `(l2Error (↑P) (fun o => plmG PX P o.1.1) fun o => plmG PX Phat o.1.1) = 0 ∧ (l2Error (↑P) (fun o => plmQ PX P o.1.1) fun o => plmQ PX Phat o.1.1) = 0`. -/
lemma candidate_means_zero {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (t : ℝ) (hRep : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (interactionDensity p t))
    (hPX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) :
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmG PX P o.1.1) (fun o => plmG PX Phat o.1.1)=0 ∧
    l2Error (P : Measure ((AteCube K × Bool) × Bool)) (fun o => plmQ PX P o.1.1) (fun o => plmQ PX Phat o.1.1)=0 := by
  have hA := actual_plm_means PX Phat p hp
  have hP := actual_plm_means PX P (interactionDensity p t) hRep
  rw [(means_preserved p t).1,(means_preserved p t).2] at hP
  have hEq : ∀ᵐ x ∂(PX : Measure (AteCube K)),plmG PX P x=plmG PX Phat x ∧ plmQ PX P x=plmQ PX Phat x := by
    filter_upwards [hA.1,hA.2,hP.1,hP.2] with x hga hqa hgp hqp
    exact ⟨hgp.trans hga.symm,hqp.trans hqa.symm⟩
  have hPull := PlmNonlinearComponents.fixed_covariate_pullback PX P hPX _ hEq
  constructor
  · unfold l2Error
    have hZero : (fun o : (AteCube K × Bool) × Bool => plmG PX P o.1.1-plmG PX Phat o.1.1) =ᵐ[(P : Measure _)] 0 := by
      filter_upwards [hPull] with o ho
      exact sub_eq_zero.mpr ho.1
    rw [eLpNorm_congr_ae hZero]
    simp
  · unfold l2Error
    have hZero : (fun o : (AteCube K × Bool) × Bool => plmQ PX P o.1.1-plmQ PX Phat o.1.1) =ᵐ[(P : Measure _)] 0 := by
      filter_upwards [hPull] with o ho
      exact sub_eq_zero.mpr ho.2
    rw [eLpNorm_congr_ae hZero]
    simp


/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p`](hyp:hp), and [the identity `Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX`](hyp:hX), and [the almost-everywhere identities `∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x))`](hyp:hFactor), and [positivity `0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U`](hyp:hBox), and [the quantitative bound `|t| ≤ parameterCap l r`](hyp:ht). Then [Constructs an actual original PLM local candidate at every admitted signed time,in every nuisance-radius neighborhood,with exact shifted ECC target](goal).

The conclusion in notation is `∃ P, RepresentsDensity (binaryReference ↑PX) P (PlmParametricComponents.interactionDensity p t) ∧ P.map ⋯ = PX ∧ P ∈ applicationLawClass (binaryReference ↑PX) (fun x => True) p r (l / 2) (2 * U) ∧ (∀ (εg εq : NNReal), P ∈ plmNeighborhoodClass PX Phat εg εq) ∧ Definitions.PlmEccTarget PX P = (θ + t) * ∫ (x : AteCube K), binaryPropensity p x * (1 - binaryPropensity p x) ∂↑PX`. -/
lemma interaction_candidate {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (θ : ℝ) (hFactor : ∀ᵐ x ∂(PX : Measure (AteCube K)),p ((x,true),true)=binaryPropensity p x*(rawOutcomeMean p x+θ*(1-binaryPropensity p x)))
    (l U r : ℝ) (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (t : ℝ) (ht : |t| ≤ parameterCap l r) :
    ∃ P : ProbabilityMeasure ((AteCube K × Bool) × Bool),
      RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (interactionDensity p t) ∧
      P.map (measurable_fst.comp measurable_fst).aemeasurable=PX ∧
      P ∈ applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) ∧
      (∀ εg εq : ℝ≥0,P ∈ plmNeighborhoodClass PX Phat εg εq) ∧
      Definitions.PlmEccTarget PX P=(θ+t)*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
  let μ := binaryReference (PX : Measure (AteCube K))
  let p' := interactionDensity p t
  have hBounds := density_bounds PX Phat p hp hX l U r hBox t ht
  have hMeas : Measurable p' := hp.1.add ((interaction_measurable p hp.1).const_mul t)
  have hPos : ∀ᵐ o ∂μ,0 < p' o := hBounds.mono fun o ho => (half_pos hBox.1).trans_le ho.1
  have hInt : Integrable p' μ := by
    let : IsFiniteMeasure μ := by dsimp only [μ,binaryReference];infer_instance
    apply Integrable.of_bound hMeas.aestronglyMeasurable (2*U)
    filter_upwards [hBounds] with o ho
    rw [Real.norm_eq_abs,abs_of_nonneg ((half_pos hBox.1).le.trans ho.1)]
    exact ho.2.1
  have hMass : ∀ᵐ x ∂(PX : Measure (AteCube K)),binaryCovariateMass p' x=1 :=
    (covariate_mass_one PX Phat p hp hX).mono fun x hx => (covariate_mass_preserved p t x).trans hx
  obtain ⟨P,hRep,hPX⟩ := probability_of_normalized_cells PX p' hMeas hInt (hPos.mono fun _ h => h.le) hMass
  have hFactor' : ∀ᵐ x ∂(PX : Measure (AteCube K)),p' ((x,true),true)=binaryPropensity p' x*(rawOutcomeMean p' x+(θ+t)*(1-binaryPropensity p' x)) :=
    hFactor.mono fun x hx => factorization_preserved p θ t x hx
  have hPLM := law_condition_of_factorization PX P p' hRep hPX hPos (θ+t) hFactor'
  have hZero := candidate_means_zero PX Phat P p hp t hRep hPX
  have hDist := AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μ p' p r (hBounds.mono fun o ho => ho.2.2)
  have hTarget := target_of_factorization PX P p' hRep hPX (θ+t) hFactor'
  rw [(means_preserved p t).1] at hTarget
  refine ⟨P,hRep,hPX,⟨p',hRep,True.intro,hDist,hBounds.mono (fun o ho => ⟨ho.1,ho.2.1⟩)⟩,?_,hTarget⟩
  intro εg εq
  exact ⟨hPLM,by rw [hZero.1];exact bot_le,by rw [hZero.2];exact bot_le⟩

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure X)) Phat p`](hyp:hp), and [the identity `Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX`](hyp:hX), and [positivity `0 < l`](hyp:hl), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference (PX : Measure X),l ≤ p o`](hyp:hLower), and [the density representation `RepresentsDensity (binaryReference (PX : Measure X)) Pplus (interactionDensity p t)`](hyp:hPlus), and [the density representation `RepresentsDensity (binaryReference (PX : Measure X)) Pminus (interactionDensity p (-t))`](hyp:hMinus), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference (PX : Measure X),0 < interactionDensity p t o`](hyp:hPositive). Then [Proves the full single-sample two-sided IID Hellinger bound from the actual represented interaction candidates and their original baseline lower density bound](goal).

The conclusion in notation is `Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi fun x => ↑Pplus) (Measure.pi fun x => ↑Pminus) ≤ (4 / l * ∫ (o : (X × Bool) × Bool), PlmParametricComponents.interactionProfile p o ^ 2 ∂binaryReference ↑PX) * ↑n * t ^ 2`. -/
lemma iid_hellinger_bound {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (Phat Pplus Pminus : ProbabilityMeasure ((X × Bool) × Bool))
    (p : (X × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure X)) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (t l : ℝ) (hl : 0 < l) (hLower : ∀ᵐ o ∂binaryReference (PX : Measure X),l ≤ p o)
    (hPlus : RepresentsDensity (binaryReference (PX : Measure X)) Pplus (interactionDensity p t))
    (hMinus : RepresentsDensity (binaryReference (PX : Measure X)) Pminus (interactionDensity p (-t)))
    (hPositive : ∀ᵐ o ∂binaryReference (PX : Measure X),0 < interactionDensity p t o) (n : ℕ) :
    Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi (fun _ : Fin n => (Pplus : Measure ((X × Bool) × Bool))))
      (Measure.pi (fun _ : Fin n => (Pminus : Measure ((X × Bool) × Bool)))) ≤
      ((4/l)*(∫ o,(interactionProfile p o)^2 ∂binaryReference (PX : Measure X)))*(n : ℝ)*t^2 := by
  let μ := binaryReference (PX : Measure X)
  let : SigmaFinite μ := by dsimp only [μ,binaryReference];infer_instance
  let h := interactionProfile p
  have hI := (interaction_bounds PX Phat p hp hX).2.2
  have hRepP : RepresentsDensity μ Pplus (fun o => p o+t*h o) := hPlus
  have hRepM : RepresentsDensity μ Pminus (fun o => p o-t*h o) := by
    change RepresentsDensity μ Pminus (fun o => p o+(-t)*h o) at hMinus
    simpa only [neg_mul,sub_eq_add_neg] using hMinus
  have hSingle := ParametricPathComponents.two_sided_hellinger_bound μ Pplus Pminus p h t l hl hLower hRepP hRepM hPositive hI
  have hPs := Case1HellingerComponents.nonnegative_density_rep μ Pplus _ hRepP
  have hQs := Case1HellingerComponents.nonnegative_density_rep μ Pminus _ hRepM
  have hZero : ∀ᵐ o ∂μ,max 0 (p o+t*h o)=0 → max 0 (p o-t*h o)=0 := by
    filter_upwards [hPositive] with o ho
    intro heq
    have hh : max 0 (p o+t*h o)=p o+t*h o := max_eq_right ho.le
    exact False.elim (ho.ne' (hh.symm.trans heq))
  have hIID := ParametricPathComponents.hellinger_product_le_sum_density (I := Fin n) (fun _ => μ)
    (fun _ => Pplus) (fun _ => Pminus) (fun _ o => max 0 (p o+t*h o)) (fun _ o => max 0 (p o-t*h o))
    (fun _ => hPs) (fun _ => hQs) (fun _ => hZero)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hIID
  apply hIID.trans
  have hMul := mul_le_mul_of_nonneg_left hSingle (Nat.cast_nonneg n)
  exact hMul.trans_eq (by ring)


/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p`](hyp:hp), and [the prescribed covariate marginal and an integrable partially linear residual with constant slope and conditional mean zero (`PlmLawCondition PX Phat`)](hyp:hPLM), and [positivity `0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U`](hyp:hBox), and [positivity `0 < r`](hyp:hr), and [a margin strictly between zero and one half bounding both anchor PLM nuisance probabilities at every covariate (`Assumptions.PlmAnchorOverlap PX Phat c`)](hyp:hOverlap), and [the quantitative bound `1/2 < ξ ∧ ξ < 1`](hyp:hξ). Then [The original source inputs yield a positive root-n quantile lower rate before every positive sample count and every pair of nuisance radii,without a floor](goal).

The conclusion in notation is `∃ C, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (εg εq : NNReal), ENNReal.ofReal (C * (√↑n)⁻¹) ≤ singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass (binaryReference ↑PX) (fun x => True) p r (l / 2) (2 * U))`. -/
lemma original_root_rate {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hPLM : PlmLawCondition PX Phat) (c l U r ξ : ℝ)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hr : 0 < r) (hOverlap : Assumptions.PlmAnchorOverlap PX Phat c) (hξ : 1/2 < ξ ∧ ξ < 1) :
    ∃ C : ℝ,0 < C ∧ ∀ n : ℕ,0 < n → ∀ εg εq : ℝ≥0,
      ENNReal.ofReal (C*(Real.sqrt n)⁻¹) ≤ singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
        (plmNeighborhoodClass PX Phat εg εq ∩
          applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U)) := by
  classical
  let μ := binaryReference (PX : Measure (AteCube K))
  let h := interactionProfile p
  let S := ∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))
  have hS : 0 < S := (anchor_variance_positive PX Phat p hp hPLM c hOverlap).2
  have hPos : ∀ᵐ o ∂μ,0 < p o := hBox.2.2.mono fun o ho => hBox.1.trans_le ho.1
  obtain ⟨θ,f,_hf,_hReg,hFacts,_hAnchorTarget⟩ := original_plm_factorization_and_target PX Phat p hp hPos hPLM
  have hFactor := hFacts.mono fun x hx => hx.2
  let C_H := (4/l)*(∫ o,(h o)^2 ∂μ)
  have hC_H : 0 ≤ C_H := mul_nonneg (div_nonneg (by norm_num) hBox.1.le) (integral_nonneg fun _ => sq_nonneg _)
  let δ := (2*ξ-1)^2/4
  have hδ := RateArithmeticComponents.testing_budget_range ξ hξ
  have hδ0 : 0 < δ := hδ.1
  obtain ⟨a,ha,haCap,_ha1,haBudget⟩ := ParametricPathComponents.positive_confidence_amplitude C_H δ (parameterCap l r)
    hC_H hδ0 (parameter_cap_positive l r hBox.1 hr)
  refine ⟨a*S,mul_pos ha hS,?_⟩
  intro n hn εg εq
  let t := a/Real.sqrt (n : ℝ)
  have hAmp := ParametricPathComponents.rootn_confidence_budget n hn C_H a δ (parameterCap l r) ha haCap haBudget
  have ht : 0 < t := hAmp.1
  have htCap : |t| ≤ parameterCap l r := by simpa only [abs_of_pos ht] using hAmp.2.1
  have hmCap : |(-t)| ≤ parameterCap l r := by simpa only [abs_neg] using htCap
  obtain ⟨Pplus,hRepP,hXP,hLocalP,hFitsP,hTP⟩ := interaction_candidate PX Phat p hp hPLM.1 θ hFactor l U r hBox t htCap
  obtain ⟨Pminus,hRepM,hXM,hLocalM,hFitsM,hTM⟩ := interaction_candidate PX Phat p hp hPLM.1 θ hFactor l U r hBox (-t) hmCap
  have hPosM : ∀ᵐ o ∂μ,0 < interactionDensity p (-t) o :=
    (density_bounds PX Phat p hp hPLM.1 l U r hBox (-t) hmCap).mono fun o ho => (half_pos hBox.1).trans_le ho.1
  have hDouble : RepresentsDensity μ Pplus (interactionDensity p (-(-t))) := by simpa only [neg_neg] using hRepP
  have hHell := iid_hellinger_bound PX Phat Pminus Pplus p hp hPLM.1 (-t) l hBox.1 (hBox.2.2.mono fun o ho => ho.1)
    hRepM hDouble hPosM n
  have hBudget : Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (Pminus : Measure ((AteCube K × Bool) × Bool))))
      (Measure.pi (fun _ : Fin n => (Pplus : Measure ((AteCube K × Bool) × Bool)))) ≤ δ := by
    have hB : C_H*(n : ℝ)*t^2 ≤ δ := hAmp.2.2
    have hSame : Causalean.Stat.Minimax.hellingerSqMeasure
        (Measure.pi (fun _ : Fin n => (Pminus : Measure ((AteCube K × Bool) × Bool))))
        (Measure.pi (fun _ : Fin n => (Pplus : Measure ((AteCube K × Bool) × Bool)))) ≤ C_H*(n : ℝ)*t^2 := by
      simpa only [neg_sq] using hHell
    exact hSame.trans hB
  let Q : PUnit.{1} → ProbabilityMeasure ((AteCube K × Bool) × Bool) := fun _ => Pplus
  have hTP' : Definitions.PlmEccTarget PX Pplus=(θ+t)*S := hTP
  have hTM' : Definitions.PlmEccTarget PX Pminus=(θ-t)*S := by
    change Definitions.PlmEccTarget PX Pminus=(θ+ -t)*S at hTM
    exact hTM.trans (by ring)
  have hSep : ∀ a : PUnit.{1},Definitions.PlmEccTarget PX Pminus+2*(t*S) ≤ Definitions.PlmEccTarget PX (Q a) := by
    intro a
    change Definitions.PlmEccTarget PX Pminus+2*(t*S) ≤ Definitions.PlmEccTarget PX Pplus
    rw [hTM',hTP']
    nlinarith
  let PnPlus : Measure (Fin n → ((AteCube K × Bool) × Bool)) := Measure.pi (fun _ : Fin n => (Pplus : Measure ((AteCube K × Bool) × Bool)))
  let PnMinus : Measure (Fin n → ((AteCube K × Bool) × Bool)) := Measure.pi (fun _ : Fin n => (Pminus : Measure ((AteCube K × Bool) × Bool)))
  have hMix : (PMF.uniformOfFintype PUnit.{1}).toMeasure.bind (fun _ : PUnit.{1} => PnPlus)=PnPlus := by
    simp [Measure.bind_const]
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure PnMinus
      ((PMF.uniformOfFintype PUnit.{1}).toMeasure.bind (fun _ : PUnit.{1} => PnPlus)) ≤ δ := by
    rw [hMix]
    exact hBudget
  have hSlack : 1-ξ < (1-Real.sqrt (δ*(1-δ/4)))/2 := by
    simpa only [Definitions.TestingQuantileSlack,δ] using testing_quantile_slack_strict ξ hξ
  have hRate := PlmProductComponents.finite_mixture_quantile_bound (Definitions.PlmEccTarget PX) n ξ (t*S) δ hξ.2
    (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass μ (fun _ => True) p r (l/2) (2*U))
    Pminus ⟨hFitsM εg εq,hLocalM⟩ Q (fun _ => ⟨hFitsP εg εq,hLocalP⟩) hSep hH
    (by change (2*ξ-1)^2/4 < 2;linarith [hδ.2]) hSlack
  have hScale : t*S=(a*S)*(Real.sqrt n)⁻¹ := by dsimp only [t];ring
  simpa only [hScale] using hRate

/-- With [nonnegativity of `x`](hyp:hx); [nonnegativity of `y`](hyp:hy); [the parameter `R` in `ENNReal`](hyp:R); [the bound `ENNReal.ofReal (Cp * x) ≤ R`](hyp:hP); [the bound `ENNReal.ofReal (Cr * y) ≤ R`](hyp:hR), [Combines positive product and root lower bounds through their maximum into the original sum rate in extended minimax risk](goal). -/
lemma combine_positive_rates (Cp Cr x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (R : ℝ≥0∞)
    (hP : ENNReal.ofReal (Cp*x) ≤ R) (hR : ENNReal.ofReal (Cr*y) ≤ R) :
    ENNReal.ofReal ((min Cp Cr/2)*(x+y)) ≤ R := by
  have hPX : min Cp Cr*x ≤ Cp*x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx
  have hRY : min Cp Cr*y ≤ Cr*y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy
  have hBoth : (min Cp Cr/2)*(x+y) ≤ max (Cp*x) (Cr*y) := by
    nlinarith [le_max_left (Cp*x) (Cr*y),le_max_right (Cp*x) (Cr*y)]
  apply (ENNReal.ofReal_le_ofReal hBoth).trans
  rcases le_total (Cp*x) (Cr*y) with h | h
  · simpa only [max_eq_right h] using hR
  · simpa only [max_eq_left h] using hP

/-- Assume [the equality `↑PX = ateCubeReference K`](hyp:hU); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference ↑PX) Phat p`)](hyp:hp); [the prescribed covariate marginal and a constant scalar slope with a measurable baseline whose integrable binary residual has zero conditional mean given treatment and covariates (`PlmLawCondition PX Phat`)](hyp:hPLM); [the PLM dimension and confidence-level restrictions (`Assumptions.PlmDimensionQuantile K ξ`)](hyp:hpar); [the PLM anchor overlap conditions (`Assumptions.PlmAnchorOverlap PX Phat c`)](hyp:hOverlap); [the numerical bounds `0 < l ∧ l ≤ U ∧ ∀ᵐ (o : (AteCube K × Bool) × Bool) ∂binaryReference ↑PX, l ≤ p o ∧ p o ≤ U`](hyp:hBox); [positivity of `r`](hyp:hr). Then [Proves the complete original PLM product-plus-root rate with one positive constant and radius ceiling before all positive sample counts and both arbitrary small nuisance radii](goal).

In notation: `∃ ε₀ C, 0 < ε₀ ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (εg εq : NNReal), ↑εg ≤ ε₀ → ↑εq ≤ ε₀ → ENNReal.ofReal (C * (↑εg * ↑εq + (√↑n)⁻¹)) ≤ singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass (binaryReference ↑PX) (fun x => True) p r (l / 2) (2 * U))`. -/
lemma original_full_rate (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K))=ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p) (hPLM : PlmLawCondition PX Phat)
    (c l U r ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hOverlap : Assumptions.PlmAnchorOverlap PX Phat c)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U) (hr : 0 < r) :
    ∃ ε₀ C : ℝ,0 < ε₀ ∧ 0 < C ∧ ∀ n : ℕ,0 < n → ∀ εg εq : ℝ≥0,
      (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C*((εg : ℝ)*(εq : ℝ)+(Real.sqrt n)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U)) := by
  obtain ⟨ε₀,Cp,hε₀,hCp,hProduct⟩ := PlmProductComponents.original_product_rate K PX hU Phat p hp hPLM c l U r ξ hpar hOverlap hBox hr
  obtain ⟨Cr,hCr,hRoot⟩ := original_root_rate PX Phat p hp hPLM c l U r ξ hBox hr hOverlap hpar.2
  refine ⟨ε₀,min Cp Cr/2,hε₀,half_pos (lt_min hCp hCr),?_⟩
  intro n hn εg εq hεg hεq
  exact combine_positive_rates Cp Cr _ _ (by positivity) (by positivity) _
    (hProduct n hn εg εq hεg hεq) (hRoot n hn εg εq)

end Papers.GeneralFunctional.PlmParametricComponents
