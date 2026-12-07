module
public import Papers.GeneralFunctional.DsFlatFeasibilityComponents
public import Papers.GeneralFunctional.DsRawDirectionComponents
public import Papers.GeneralFunctional.AttLiftedFeasibilityComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Papers.GeneralFunctional.DsLiftedFeasibilityComponents

universe v

/-- Assume [`R` belongs to `laws`](hyp:hR). Then [An actual lifted joint law and its actual training marginal belong to the original full absent noShift model](goal). -/
lemma lifted_no_shift_member {X : Type*} [MeasurableSpace X]
    (laws : Set (ProbabilityMeasure (X × Bool))) (R : ProbabilityMeasure (X × Bool)) (hR : R ∈ laws) :
    ((liftAbsentLaw R : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool)),trainingMarginal (liftAbsentLaw R)) ∈
      (absentModel laws trainingMarginal : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1}))) := by
  refine ⟨R,hR,rfl,?_⟩
  exact AttLawComponents.marginal_lift R

/-- Assume [membership `R ∈ applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u`](hyp:hR); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) R ρ`)](hyp:hρ); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) (trainingMarginal (liftAbsentLaw R)) q`)](hyp:hq). Then [Every represented raw lifted joint version is originally admissible with an actual represented target marginal,using source AE boxes and density uniqueness](goal).

In notation: `Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool), l ≤ h o ∧ h o ≤ u} (absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r l u) trainingMarginal) (liftAbsentLaw R) (trainingMarginal (liftAbsentLaw R)) (fun o => ρ (o.1.1, o.2)) q`. -/
lemma raw_lifted_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (phat : X × Bool → ℝ) (r l u : ℝ)
    (R : ProbabilityMeasure (X × Bool))
    (hR : R ∈ applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u)
    (ρ : X × Bool → ℝ) (hρ : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) R ρ)
    (q : X × PUnit.{v+1} → ℝ)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (trainingMarginal (liftAbsentLaw R)) q) :
    Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l ≤ h o ∧ h o ≤ u}
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r l u) trainingMarginal)
      (liftAbsentLaw R) (trainingMarginal (liftAbsentLaw R)) (fun o => ρ (o.1.1,o.2)) q := by
  have hMember := lifted_no_shift_member _ R hR
  have hRep := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure Bool) R ρ hρ
  refine ⟨hMember,hRep,hq,?_⟩
  obtain ⟨ρ₀,hρ₀,_hRegular,_hDistance,hBox⟩ := hR
  have hAE : ρ =ᵐ[μX.prod (Measure.count : Measure Bool)] ρ₀ :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ R ρ hρ).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ R ρ₀ hρ₀)
  filter_upwards [Measure.ae_ae_of_ae_prod hAE,Measure.ae_ae_of_ae_prod hBox] with x hx hb
  refine ⟨?_,Integrable.of_finite,Integrable.of_finite⟩
  intro o
  change l ≤ ρ (x,o.2) ∧ ρ (x,o.2) ≤ u
  rw [Measure.ae_count_iff.mp hx o.2]
  exact Measure.ae_count_iff.mp hb o.2


/-- Assume [almost-everywhere validity of the observation predicate (`∀ᵐ (o : (X × PUnit.{v + 1}) × Bool) ∂(μX.prod Measure.count).prod Measure.count, pred o`)](hyp:h). Then [A joint reference-AE predicate remains true after dropping the unused singleton coordinate without global pointwise strengthening](goal).

In notation: `∀ᵐ (o : X × Bool) ∂μX.prod Measure.count, pred ((o.1, PUnit.unit), o.2)`. -/
lemma joint_ae_drop {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (pred : (X × PUnit.{v+1}) × Bool → Prop)
    (h : ∀ᵐ o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool),pred o) :
    ∀ᵐ o : X × Bool ∂μX.prod (Measure.count : Measure Bool),pred ((o.1,PUnit.unit),o.2) := by
  have hCov := (Measure.ae_ae_of_ae_prod h).mono fun _ hx => Measure.ae_count_iff.mp hx
  have hX := (Measure.ae_ae_of_ae_prod hCov).mono fun _ hx => Measure.ae_count_iff.mp hx PUnit.unit
  exact ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hX).mono fun o ho => ho o.2

/-- Assume [the predicate holding almost everywhere `∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),pred o`](hyp:h). Then [A flat joint reference-AE predicate remains true after adding the original unused singleton coordinate](goal).

The conclusion in notation is `∀ᵐ (o : (X × PUnit.{v + 1}) × Bool) ∂(μX.prod Measure.count).prod Measure.count, pred (o.1.1, o.2)`. -/
lemma joint_ae_lift {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (pred : X × Bool → Prop)
    (h : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),pred o) :
    ∀ᵐ o : (X × PUnit.{v+1}) × Bool ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool),pred (o.1.1,o.2) := by
  have hX := (Measure.ae_ae_of_ae_prod h).mono fun _ hx => Measure.ae_count_iff.mp hx
  have hCov := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure PUnit.{v+1}))).ae hX
  exact ((Measure.quasiMeasurePreserving_fst (μ := μX.prod (Measure.count : Measure PUnit.{v+1}))
    (ν := (Measure.count : Measure Bool))).ae hCov).mono fun o ho => ho o.2

/-- Assume [positivity `0 < ε`](hyp:hε), and [positivity `0 < B`](hyp:hB), and [the almost-everywhere bounds `∀ᵐ o ∂μ,|g o| ≤ B`](hyp:hg), and [the almost-everywhere bounds `∀ᵐ o ∂μ,|h o| ≤ B`](hyp:hh), and [the quantitative bound `|s| ≤ ε/(4*B)`](hyp:hs), and [the quantitative bound `|t| ≤ ε/(4*B)`](hyp:ht). Then [The original raw density-distance bound holds under an AE component cap for both time signs and zero steps](goal).

The conclusion in notation is `densityDistance μ (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal ε`. -/
lemma two_parameter_density_distance {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (p g h : E → ℝ) (ε B : ℝ) (hε : 0 < ε) (hB : 0 < B)
    (hg : ∀ᵐ o ∂μ,|g o| ≤ B) (hh : ∀ᵐ o ∂μ,|h o| ≤ B)
    (s t : ℝ) (hs : |s| ≤ ε/(4*B)) (ht : |t| ≤ ε/(4*B)) :
    densityDistance μ (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal ε := by
  apply AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μ _ _ ε
  filter_upwards [hg,hh] with o hgo hho
  have hStep := AteDirectionFeasibilityComponents.two_parameter_step_bound ε B (g o) (h o) s t hε hB hgo hho hs ht
  change |p o+s*g o+t*h o-p o| ≤ ε
  rw [show p o+s*g o+t*h o-p o=s*g o+t*h o by ring]
  exact hStep.trans (by linarith)


/-- Assume [`phat` represents the density of `P` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hp); [`Qhat` equals `trainingMarginal (liftAbsentLaw P)`](hyp:hQhat); [`qhat` represents the density of `Qhat` relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hq); [`l` is positive](hyp:hl); [`rModel` is positive](hyp:hrModel); [`rReg` is positive](hyp:hrReg); [`B` is positive](hyp:hB); [for almost every `o ∂μX.prod (Measure.count : Measure Bool)`, `l` is at most `phat o` and `phat o` is at most `u`](hyp:hpBox); [`d.1` is measurable](hyp:hdm); [`e.1` is measurable](hyp:hem); [`d.2` is measurable](hyp:hdkm); [`e.2` is measurable](hyp:hekm); [for almost every `o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)`, `|d.1 o|` is at most `B`](hyp:hdB); [for almost every `o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)`, `|e.1 o|` is at most `B`](hyp:heB); [for almost every `z ∂μX.prod (Measure.count : Measure PUnit.{v+1})`, `|d.2 z|` is at most `B`](hyp:hdkB); [for almost every `z ∂μX.prod (Measure.count : Measure PUnit.{v+1})`, `|e.2 z|` is at most `B`](hyp:hekB); [`(((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)).withDensityᵥ d.1).map Prod.fst` equals `(μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ d.2`](hyp:hdMap); [`(((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)).withDensityᵥ e.1).map Prod.fst` equals `(μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ e.2`](hyp:heMap). Then [One positive cap before all centered bounded modulations gives original full-model lifted presented rectangles and BOTH actual raw regularity-distance bounds,retaining nonzero target companions](goal). -/
lemma bounded_lifted_no_shift_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=trainingMarginal (liftAbsentLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (l u rModel rReg B : ℝ) (hl : 0 < l) (hrModel : 0 < rModel) (hrReg : 0 < rReg) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u)
    (d e : RawDirection (X × PUnit.{v+1}) Bool)
    (hdm : Measurable d.1) (hem : Measurable e.1) (hdkm : Measurable d.2) (hekm : Measurable e.2)
    (hdB : ∀ᵐ o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool),|d.1 o| ≤ B)
    (heB : ∀ᵐ o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool),|e.1 o| ≤ B)
    (hdkB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),|d.2 z| ≤ B)
    (hekB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),|e.2 z| ≤ B)
    (hdMap : (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)).withDensityᵥ d.1).map Prod.fst=
      (μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ d.2)
    (heMap : (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)).withDensityᵥ e.1).map Prod.fst=
      (μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ e.2) :
    let model := (absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) phat rModel (l/2) (2*u)) trainingMarginal :
      Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
    ∃ ct : ℝ,0 < ct ∧ ct ≤ 1/2 ∧ ∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) (modulateRaw ψ d) →
      RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) (modulateRaw ψ e) →
      PresentedRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pHat qhat
        (modulateRaw ψ d) (modulateRaw ψ e) ct ct ∧
      ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
        densityDistance ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool))
          (Definitions.twoParameterDensity pHat (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t) pHat ≤ ENNReal.ofReal rReg ∧
        densityDistance (μX.prod (Measure.count : Measure PUnit.{v+1}))
          (Definitions.twoParameterDensity qhat (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t) qhat ≤ ENNReal.ofReal rReg := by
  dsimp only
  let μ := μX.prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let μL := ν.prod (Measure.count : Measure Bool)
  let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass μ (fun _ => True) phat rModel (l/2) (2*u)) trainingMarginal
  let ρ := min rModel rReg
  let ε := min (l/2) ρ
  have hρ : 0 < ρ := lt_min hrModel hrReg
  have hε : 0 < ε := lt_min (half_pos hl) hρ
  let ct := min (1/2) (ε/(4*B))
  have hct : 0 < ct := lt_min (by norm_num) (div_pos hε (by positivity))
  have hI (f : (X × PUnit.{v+1}) × Bool → ℝ) (hm : Measurable f) (hb : ∀ᵐ o ∂μL,|f o| ≤ B) : Integrable f μL :=
    Integrable.of_bound hm.aestronglyMeasurable B (hb.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  have hK (f : X × PUnit.{v+1} → ℝ) (hm : Measurable f) (hb : ∀ᵐ z ∂ν,|f z| ≤ B) : Integrable f ν :=
    Integrable.of_bound hm.aestronglyMeasurable B (hb.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  have hdI := hI d.1 hdm hdB
  have heI := hI e.1 hem heB
  have hdkI := hK d.2 hdkm hdkB
  have hekI := hK e.2 hekm hekB
  have hBase : RepresentsDensity μL (liftAbsentLaw P) pHat := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure Bool) P phat hp
  refine ⟨ct,hct,min_le_left _ _,?_⟩
  intro ψ hψ hψB hDC hEC
  have hMul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ B) : |a*b| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hdm' : Measurable (modulateRaw ψ d).1 := (hψ.comp (measurable_fst.comp measurable_fst)).mul hdm
  have hem' : Measurable (modulateRaw ψ e).1 := (hψ.comp (measurable_fst.comp measurable_fst)).mul hem
  have hdkm' : Measurable (modulateRaw ψ d).2 := (hψ.comp measurable_fst).mul hdkm
  have hekm' : Measurable (modulateRaw ψ e).2 := (hψ.comp measurable_fst).mul hekm
  obtain ⟨hdI',hdkI'⟩ := modulated_no_shift_integrable μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    d.1 d.2 hdI hdkI ψ hψ 1 hψB
  obtain ⟨heI',hekI'⟩ := modulated_no_shift_integrable μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    e.1 e.2 heI hekI ψ hψ 1 hψB
  have hdB' : ∀ᵐ o ∂μL,|(modulateRaw ψ d).1 o| ≤ B := hdB.mono fun o ho => hMul _ _ (hψB o.1.1) ho
  have heB' : ∀ᵐ o ∂μL,|(modulateRaw ψ e).1 o| ≤ B := heB.mono fun o ho => hMul _ _ (hψB o.1.1) ho
  have hdkB' : ∀ᵐ z ∂ν,|(modulateRaw ψ d).2 z| ≤ B := hdkB.mono fun z hz => hMul _ _ (hψB z.1) hz
  have hekB' : ∀ᵐ z ∂ν,|(modulateRaw ψ e).2 z| ≤ B := hekB.mono fun z hz => hMul _ _ (hψB z.1) hz
  have hdMap' := modulated_no_shift_marginal μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    d.1 d.2 hdI hdkI hdMap.symm ψ hψ 1 hψB
  have heMap' := modulated_no_shift_marginal μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    e.1 e.2 heI hekI heMap.symm ψ hψ 1 hψB
  let dg := fun o : X × Bool => (modulateRaw ψ d).1 ((o.1,PUnit.unit),o.2)
  let eg := fun o : X × Bool => (modulateRaw ψ e).1 ((o.1,PUnit.unit),o.2)
  have hDrop : Measurable (fun o : X × Bool => ((o.1,PUnit.unit),o.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hdgm : Measurable dg := hdm'.comp hDrop
  have hegm : Measurable eg := hem'.comp hDrop
  have hdgB : ∀ᵐ o ∂μ,|dg o| ≤ B := joint_ae_drop μX _ hdB'
  have hegB : ∀ᵐ o ∂μ,|eg o| ≤ B := joint_ae_drop μX _ heB'
  have hdgI : Integrable dg μ := Integrable.of_bound hdgm.aestronglyMeasurable B (hdgB.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  have hegI : Integrable eg μ := Integrable.of_bound hegm.aestronglyMeasurable B (hegB.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  have hd0 : (μ.withDensityᵥ dg) Set.univ=0 :=
    (AttLiftedFeasibilityComponents.joint_signed_mass_drop μX (Measure.count : Measure Bool) (modulateRaw ψ d).1 hdI' hdgI).symm.trans hDC.1
  have he0 : (μ.withDensityᵥ eg) Set.univ=0 :=
    (AttLiftedFeasibilityComponents.joint_signed_mass_drop μX (Measure.count : Measure Bool) (modulateRaw ψ e).1 heI' hegI).symm.trans hEC.1
  constructor
  · intro s t hs ht
    obtain ⟨R,hLaw,_hSignedFlat,hRepFlat,_hDistFlat⟩ := DsFlatFeasibilityComponents.joint_rectangle_endpoint μX P phat dg eg hp
      hdgm hdgI hegm hegI hd0 he0 l u ρ B hl hρ hB hpBox hdgB hegB s t
      (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
    have hLawLarge : R ∈ applicationLawClass μ (fun _ => True) phat rModel (l/2) (2*u) := by
      obtain ⟨f,hf,hRegular,hDist,hBox⟩ := hLaw
      exact ⟨f,hf,hRegular,hDist.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)),hBox⟩
    have hRaw : (fun o : (X × PUnit.{v+1}) × Bool => Definitions.twoParameterDensity phat dg eg s t (o.1.1,o.2))=
        Definitions.twoParameterDensity pHat (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t := by
      funext o
      rcases o with ⟨⟨x,a⟩,y⟩
      cases a
      rfl
    have hRepLift : RepresentsDensity μL (liftAbsentLaw R)
        (Definitions.twoParameterDensity pHat (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t) := by
      have hLift : RepresentsDensity μL (liftAbsentLaw R)
          (fun o => Definitions.twoParameterDensity phat dg eg s t (o.1.1,o.2)) :=
        AttPresentationComponents.joint_density_lift μX (Measure.count : Measure Bool) R _ hRepFlat
      rw [hRaw] at hLift
      exact hLift
    have hSigned := AttLiftedFeasibilityComponents.represented_two_parameter_signed μL (liftAbsentLaw P) (liftAbsentLaw R)
      pHat (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t hBase hRepLift hdI' heI'
    obtain ⟨hTargetSigned,hTargetRep⟩ := DsFlatFeasibilityComponents.target_rectangle_presentation ν
      (liftAbsentLaw P) (liftAbsentLaw R) Qhat hQhat pHat (modulateRaw ψ d).1 (modulateRaw ψ e).1
      qhat (modulateRaw ψ d).2 (modulateRaw ψ e).2 hq hdkm' hekm' hdkI' hekI' hdMap' heMap' s t hSigned hRepLift
    have hAd := raw_lifted_admissible μX phat rModel (l/2) (2*u) R hLawLarge _ hRepFlat _ hTargetRep
    rw [hRaw] at hAd
    exact ⟨liftAbsentLaw R,trainingMarginal (liftAbsentLaw R),hSigned,hTargetSigned,hAd⟩
  · intro s t hs ht
    have hS := hs.trans (min_le_right _ _)
    have hT := ht.trans (min_le_right _ _)
    have hLe : ε ≤ rReg := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨(two_parameter_density_distance μL pHat _ _ ε B hε hB hdB' heB' s t hS hT).trans (ENNReal.ofReal_le_ofReal hLe),
      (two_parameter_density_distance ν qhat _ _ ε B hε hB hdkB' hekB' s t hS hT).trans (ENNReal.ofReal_le_ofReal hLe)⟩


/-- With [`p` representing the density of `P` relative to `((μ₁.prod μ₂).prod μW)`](hyp:hp); [`q` representing the density of `Q` relative to `(μ₁.prod μ₂)`](hyp:hq); [`(pSel P)` representing the density of `P` relative to `((μ₁.prod μ₂).prod μW)`](hyp:hpBase); [`(qSel Q)` representing the density of `Q` relative to `(μ₁.prod μ₂)`](hyp:hqBase); [for every `(R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂))`, whenever membership of `(R, S)` in `model`, `(pSel R)` representing the density of `R` relative to `((μ₁.prod μ₂).prod μW)`](hyp:hpAll); [for every `(R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂))`, whenever membership of `(R, S)` in `model`, `(qSel S)` representing the density of `S` relative to `(μ₁.prod μ₂)`](hyp:hqAll); [strict positivity of `ct`](hyp:hct); [actual probability-law pairs realizing the signed affine sums and admissible literal two-direction density presentations throughout the specified closed rectangle for `μ₁ μ₂ μW M model P Q p q d d ct ct`](hyp:hRect); [for every `(t : ℝ)`, whenever the bound `|t| ≤ ct`, the bound `densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.twoParameterDensity p d.1 d.1 t 0) p ≤ ENNReal.ofReal r` and the bound `densityDistance (μ₁.prod μ₂) (Definitions.twoParameterDensity q d.2 d.2 t 0) q ≤ ENNReal.ofReal r`](hyp:hDist), [Actual self-pair rectangles and represented selector versions yield the full original joint local path with BOTH selected density distances finite](goal). -/
lemma joint_path_of_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pSel : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qSel : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p) (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (hpBase : RepresentsDensity ((μ₁.prod μ₂).prod μW) P (pSel P))
    (hqBase : RepresentsDensity (μ₁.prod μ₂) Q (qSel Q))
    (hpAll : ∀ R S,(R,S) ∈ model → RepresentsDensity ((μ₁.prod μ₂).prod μW) R (pSel R))
    (hqAll : ∀ R S,(R,S) ∈ model → RepresentsDensity (μ₁.prod μ₂) S (qSel S))
    (d : RawDirection (Z₁ × Z₂) W) (ct r : ℝ) (hct : 0 < ct)
    (hRect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d d ct ct)
    (hDist : ∀ t : ℝ,|t| ≤ ct →
      densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.twoParameterDensity p d.1 d.1 t 0) p ≤ ENNReal.ofReal r ∧
      densityDistance (μ₁.prod μ₂) (Definitions.twoParameterDensity q d.2 d.2 t 0) q ≤ ENNReal.ofReal r) :
    Assumptions.JointDirectionLocalPath ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pSel qSel model P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2) := by
  refine ⟨ct,hct,?_⟩
  intro t ht
  obtain ⟨R,S,hR,hS,hAd⟩ := hRect t 0 ht (by simpa using hct.le)
  have hAEEndP : pSel R =ᵐ[(μ₁.prod μ₂).prod μW] Definitions.twoParameterDensity p d.1 d.1 t 0 :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ R _ (hpAll R S hAd.1)).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ R _ hAd.2.1)
  have hAEBaseP : pSel P =ᵐ[(μ₁.prod μ₂).prod μW] p :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P _ hpBase).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P _ hp)
  have hAEEndQ : qSel S =ᵐ[μ₁.prod μ₂] Definitions.twoParameterDensity q d.2 d.2 t 0 :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ S _ (hqAll R S hAd.1)).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ S _ hAd.2.2.1)
  have hAEBaseQ : qSel Q =ᵐ[μ₁.prod μ₂] q :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q _ hqBase).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q _ hq)
  have hDistP : densityDistance ((μ₁.prod μ₂).prod μW) (pSel R) (pSel P) < ⊤ :=
    (eLpNorm_congr_ae (hAEEndP.sub hAEBaseP)).trans_lt ((hDist t ht).1.trans_lt ENNReal.ofReal_lt_top)
  have hDistQ : densityDistance (μ₁.prod μ₂) (qSel S) (qSel Q) < ⊤ :=
    (eLpNorm_congr_ae (hAEEndQ.sub hAEBaseQ)).trans_lt ((hDist t ht).2.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
    by simpa only [zero_smul,add_zero] using hS,hAd.1,hDistP,hDistQ⟩

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat`](hyp:hp), and [the identity `Qhat=trainingMarginal (liftAbsentLaw P)`](hyp:hQhat), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat`](hyp:hq), and [positivity `0 < l`](hyp:hl), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [the almost-everywhere bounds `∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox), and [measurability of `d.1`](hyp:hdm), and [measurability of `d.2`](hyp:hdkm), and [the almost-everywhere bounds `∀ᵐ o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool),|d.1 o| ≤ B`](hyp:hdB), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),|d.2 z| ≤ B`](hyp:hdkB), and [the identity `(((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)).withDensityᵥ d.1).map Prod.fst= (μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ d.2`](hyp:hdMap), and [zero integral of both raw direction densities (`RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) d`)](hyp:hCenter). Then [The bounded centered no-shift-compatible lifted direction is a joint perturbation and admits a positive common radius realizing every centered unit-bounded measurable covariate modulation in the same no-shift lifted model](goal).

Every centered bounded noShift-compatible raw pair satisfies BOTH original JointPerturbation atoms and the COMPLETE original Z1ModulationPath on the full lifted DS model.

The conclusion in notation is `have μL := (μX.prod Measure.count).prod Measure.count; have ν := μX.prod Measure.count; have model := absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r (l / 2) (2 * u)) trainingMarginal; have pSel := absentPresentation μX Measure.count (fun x => True) P phat; have qSel := applicationDensity ν fun x => True; Definitions.JointPerturbation μL ν pSel qSel model (liftAbsentLaw P) Qhat (μL.withDensityᵥ d.1) (ν.withDensityᵥ d.2) ∧ Assumptions.Z1ModulationPath μX Measure.count Measure.count model (liftAbsentLaw P) Qhat d.1 d.2`. -/
lemma bounded_lifted_joint_perturbation_and_modulation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (P : ProbabilityMeasure (X × Bool)) (phat : X × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=trainingMarginal (liftAbsentLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),l ≤ phat o ∧ phat o ≤ u)
    (d : RawDirection (X × PUnit.{v+1}) Bool) (hdm : Measurable d.1) (hdkm : Measurable d.2)
    (hdB : ∀ᵐ o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool),|d.1 o| ≤ B)
    (hdkB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}),|d.2 z| ≤ B)
    (hdMap : (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)).withDensityᵥ d.1).map Prod.fst=
      (μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ d.2)
    (hCenter : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) d) :
    let μL := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure Bool)
    let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
    let model := (absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal :
      Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})))
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
      absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
    let qSel : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
    Definitions.JointPerturbation μL ν pSel qSel model (liftAbsentLaw P) Qhat (μL.withDensityᵥ d.1) (ν.withDensityᵥ d.2) ∧
    Assumptions.Z1ModulationPath μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) model (liftAbsentLaw P) Qhat d.1 d.2 := by
  dsimp only
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let μL := ν.prod (Measure.count : Measure Bool)
  let pHat := fun o : (X × PUnit.{v+1}) × Bool => phat (o.1.1,o.2)
  let model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) × ProbabilityMeasure (X × PUnit.{v+1})) :=
    absentModel (applicationLawClass (μX.prod (Measure.count : Measure Bool)) (fun _ => True) phat r (l/2) (2*u)) trainingMarginal
  let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × Bool) → (X × PUnit.{v+1}) × Bool → ℝ :=
    absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) P phat
  let qSel : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ := applicationDensity ν (fun _ => True)
  obtain ⟨ct,hct,_hHalf,hData⟩ := bounded_lifted_no_shift_rectangle μX P phat hp Qhat qhat hQhat hq
    l u r r B hl hr hr hB hpBox d d hdm hdm hdkm hdkm hdB hdB hdkB hdkB hdMap hdMap
  have hOne : modulateRaw (fun _ : X => (1 : ℝ)) d=d := by
    apply Prod.ext <;> funext z <;> simp [modulateRaw]
  have hCenterOne : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool) (modulateRaw (fun _ : X => (1 : ℝ)) d) := by
    rw [hOne]
    exact hCenter
  have hRectData := hData (fun _ => 1) measurable_const (fun _ => by norm_num) hCenterOne hCenterOne
  rw [hOne] at hRectData
  have hBaseRaw : RepresentsDensity μL (liftAbsentLaw P) pHat := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure Bool) P phat hp
  have hBaseSel : RepresentsDensity μL (liftAbsentLaw P) (pSel (liftAbsentLaw P)) :=
    AttPresentationComponents.absent_presentation_represents μX (Measure.count : Measure Bool) (fun _ => True) P phat hp P phat hp
  have hBaseQSel : RepresentsDensity ν Qhat (qSel Qhat) :=
    ApplicationDensityComponents.application_density_represents ν (fun _ => True) Qhat qhat hq
  have hAll : ∀ R S,(R,S) ∈ model → Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model R S (pSel R) (qSel S) := by
    intro R S hRS
    exact DsRieszComponents.lifted_no_shift_candidate_admissible μX P phat hp r (l/2) (2*u) R S hRS
  have hPath := joint_path_of_rectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
    {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pSel qSel pHat qhat hBaseRaw hq hBaseSel hBaseQSel
    (fun R S hRS => (hAll R S hRS).2.1) (fun R S hRS => (hAll R S hRS).2.2.1) d ct r hct hRectData.1
    (fun t ht => hRectData.2 t 0 ht (by simpa using hct.le))
  have hdNorm : ∀ᵐ o ∂μL,‖d.1 o‖ ≤ B := hdB.mono fun _ h => by simpa only [Real.norm_eq_abs] using h
  have hdkNorm : ∀ᵐ z ∂ν,‖d.2 z‖ ≤ B := hdkB.mono fun _ h => by simpa only [Real.norm_eq_abs] using h
  have hdI : Integrable d.1 μL := Integrable.of_bound hdm.aestronglyMeasurable B hdNorm
  have hdkI : Integrable d.2 ν := Integrable.of_bound hdkm.aestronglyMeasurable B hdkNorm
  have hdTop : eLpNorm d.1 ⊤ μL < ⊤ := (MemLp.of_bound (p := ⊤) hdm.aestronglyMeasurable B hdNorm).2
  have hdkTop : eLpNorm d.2 ⊤ ν < ⊤ := (MemLp.of_bound (p := ⊤) hdkm.aestronglyMeasurable B hdkNorm).2
  constructor
  · exact ⟨⟨hCenter.1,hCenter.2,⟨d.1,hdm,hdI,rfl,hdTop⟩,⟨d.2,hdkm,hdkI,rfl,hdkTop⟩⟩,hPath⟩
  · apply AttLiftedFeasibilityComponents.modulation_path_of_self_rectangles μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure Bool)
      {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pHat qhat d ct hct
    intro ψ hψ hψB hC
    exact (hData ψ hψ hψB hC hC).1

end Papers.GeneralFunctional.DsLiftedFeasibilityComponents
