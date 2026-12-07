module
public import Papers.GeneralFunctional.AttRawDirectionComponents
public import Papers.GeneralFunctional.AttFlatFeasibilityComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttLiftedFeasibilityComponents

universe v

/-- With [absolute integrability of `f` under `((μX.prod Measure.count).prod μW)`](hyp:hI); [absolute integrability of `(fun o => f ((o.1, PUnit.unit), o.2))` under `(μX.prod μW)`](hyp:hFlat), [Removing a counting singleton coordinate preserves the integral of every integrable raw joint profile](goal). -/
lemma joint_integral_drop {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) [SFinite μX] [SFinite μW]
    (f : (X × PUnit.{v+1}) × W → ℝ)
    (hI : Integrable f ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod μW))
    (hFlat : Integrable (fun o : X × W => f ((o.1,PUnit.unit),o.2)) (μX.prod μW)) :
    (∫ o,f o ∂(μX.prod (Measure.count : Measure PUnit.{v+1})).prod μW)=
      ∫ o : X × W,f ((o.1,PUnit.unit),o.2) ∂μX.prod μW := by
  rw [integral_prod _ hI,integral_prod _ hI.integral_prod_left,integral_prod _ hFlat]
  congr 1
  funext x
  simp [integral_count]

/-- Assume [`f` is integrable under `((μX.prod (Measure.count : Measure PUnit.{v+1})).prod μW)`](hyp:hI); [`(fun o : X × W => f ((o.1,PUnit.unit),o.2))` is integrable under `(μX.prod μW)`](hyp:hFlat). Then [The original lifted signed mass is exactly the mass of its literal dropped raw profile](goal). -/
lemma joint_signed_mass_drop {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (μX : Measure X) (μW : Measure W) [SFinite μX] [SFinite μW]
    (f : (X × PUnit.{v+1}) × W → ℝ)
    (hI : Integrable f ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod μW))
    (hFlat : Integrable (fun o : X × W => f ((o.1,PUnit.unit),o.2)) (μX.prod μW)) :
    (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod μW).withDensityᵥ f) Set.univ=
      ((μX.prod μW).withDensityᵥ (fun o : X × W => f ((o.1,PUnit.unit),o.2))) Set.univ := by
  rw [withDensityᵥ_apply hI MeasurableSet.univ,withDensityᵥ_apply hFlat MeasurableSet.univ,
    Measure.restrict_univ,Measure.restrict_univ,joint_integral_drop μX μW f hI hFlat]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Q q`)](hyp:hq). Then [Any raw density representing a singleton-lifted target probability has integrable unit section of total mass one](goal).

In notation: `Integrable (fun x => q (x, PUnit.unit)) μX ∧ ∫ (x : X), q (x, PUnit.unit) ∂μX = 1`. -/
lemma target_unit_section_mass {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX]
    (Q : ProbabilityMeasure (X × PUnit.{v+1})) (q : X × PUnit.{v+1} → ℝ)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Q q) :
    Integrable (fun x => q (x,PUnit.unit)) μX ∧ (∫ x,q (x,PUnit.unit) ∂μX)=1 := by
  have hI := DensityPresentationComponents.represented_density_integrable _ Q q hq
  have hMass := EqdFeasibilityComponents.represented_density_integral _ Q q hq
  constructor
  · simpa [integral_count] using hI.integral_prod_left
  · rw [integral_prod _ hI] at hMass
    simpa [integral_count] using hMass

/-- Assume [the overlap constant strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc), and [the identity `Assumptions.AttAnchorOverlap (fun o => p (o.1.1,(o.1.2,o.2))) c`](hyp:hOverlap), and [the identity `Assumptions.AttAnchorMarginalBounds (fun o => p (o.1.1,(o.1.2,o.2))) q l u`](hyp:hBounds). Then [Original ATT anchor assumptions give the full original joint cell box without any no-shift condition](goal).

The conclusion in notation is `l * c ^ 2 ≤ p o ∧ p o ≤ u`. -/
lemma original_anchor_cell_bounds {X : Type*}
    (p : X × (Bool × Bool) → ℝ) (q : X → ℝ) (c l u : ℝ)
    (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => p (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => p (o.1.1,(o.1.2,o.2))) q l u) :
    ∀ o,l*c^2 ≤ p o ∧ p o ≤ u := by
  have hMarginal : Assumptions.AteAnchorMarginalBounds
      (binaryCovariateMass (fun o => p (o.1.1,(o.1.2,o.2)))) l u :=
    ⟨hBounds.1,hBounds.2.1,fun x => ⟨(hBounds.2.2 x).1,(hBounds.2.2 x).2.1⟩⟩
  have hCell := AteApplicationComponents.anchor_binary_cell_bounds
    (fun o => p (o.1.1,(o.1.2,o.2))) c l u hc hOverlap hMarginal
  intro o
  exact hCell o.1 o.2.1 o.2.2

/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp); [`(Definitions.twoParameterDensity p g h s t)` represents the density of `R` relative to `μ`](hyp:hR); [`g` is integrable under `μ`](hyp:hg); [`h` is integrable under `μ`](hyp:hh). Then [Two actual represented densities identify the exact two-parameter signed probability path](goal). -/
lemma represented_two_parameter_signed {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P R : ProbabilityMeasure E) (p g h : E → ℝ)
    (s t : ℝ) (hp : RepresentsDensity μ P p) (hR : RepresentsDensity μ R (Definitions.twoParameterDensity p g h s t))
    (hg : Integrable g μ) (hh : Integrable h μ) :
    (R : Measure E).toSignedMeasure=(P : Measure E).toSignedMeasure+s • μ.withDensityᵥ g+t • μ.withDensityᵥ h := by
  have hpI := DensityPresentationComponents.represented_density_integrable μ P p hp
  rw [← DensityPresentationComponents.represented_density_signed μ R _ hR,
    ← DensityPresentationComponents.represented_density_signed μ P p hp]
  change μ.withDensityᵥ ((p+(fun o => s*g o))+(fun o => t*h o))=_
  rw [withDensityᵥ_add (hpI.add (hg.const_mul s)) (hh.const_mul t),withDensityᵥ_add hpI (hg.const_mul s),
    Case1FeasibilityComponents.density_scale,Case1FeasibilityComponents.density_scale]

/-- With [membership of `(P, Q)` in `model`](hyp:hModel); [`p` representing the density of `P` relative to `((μX.prod Measure.count).prod Measure.count)`](hyp:hp); [`q` representing the density of `Q` relative to `(μX.prod Measure.count)`](hyp:hq); [for every `(o : (X × PUnit.{v + 1}) × Bool × Bool)`, the bound `l ≤ p o` and the bound `p o ≤ u`](hyp:hBox), [Pointwise raw cell bounds give full original singleton admissibility for actual represented candidate laws](goal). -/
lemma raw_lifted_admissible {X : Type*} [MeasurableSpace X]
    (μX : Measure X)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ) (l u : ℝ)
    (hModel : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) P p)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Q q)
    (hBox : ∀ o,l ≤ p o ∧ p o ≤ u) :
    Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} model P Q p q := by
  refine ⟨hModel,hp,hq,ae_of_all _ fun x => ⟨?_,Integrable.of_finite,Integrable.of_finite⟩⟩
  intro o
  exact hBox ((x,o.1),o.2)

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P phat`)](hyp:hp); [the equality `Qhat = liftAbsentTarget (attTargetLaw P)`](hyp:hQhat); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Qhat qhat`)](hyp:hq); [positivity of `↑P {o | o.2.1 = true}`](hyp:hTreated); [positivity of `l`](hyp:hl); [positivity of `rModel`](hyp:hrModel); [positivity of `rReg`](hyp:hrReg); [positivity of `B`](hyp:hB); [the quantified bounds `∀ (o : X × Bool × Bool), l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox); [measurability (`Measurable d.1`)](hyp:hdm); [measurability (`Measurable e.1`)](hyp:hem); [the equality `d.2 = 0`](hyp:hdK); [the equality `e.2 = 0`](hyp:heK); [the quantified bounds `∀ (o : (X × PUnit.{v + 1}) × Bool × Bool), |d.1 o| ≤ B`](hyp:hdB); [the quantified bounds `∀ (o : (X × PUnit.{v + 1}) × Bool × Bool), |e.1 o| ≤ B`](hyp:heB); [the pointwise identities or nonvanishing requirements `∀ (z : X × PUnit.{v + 1}) (y : Bool), d.1 (z, true, y) = 0`](hyp:hdControl); [the pointwise identities or nonvanishing requirements `∀ (z : X × PUnit.{v + 1}) (y : Bool), e.1 (z, true, y) = 0`](hyp:heControl). Then [A single positive cap realizes every centered bounded control modulation in the original full lifted model and its separate regularity neighborhood](goal). -/
lemma bounded_control_lifted_modulation_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=liftAbsentTarget (attTargetLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (hTreated : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true})
    (l u rModel rReg B : ℝ) (hl : 0 < l) (hrModel : 0 < rModel) (hrReg : 0 < rReg) (hB : 0 < B)
    (hpBox : ∀ o,l ≤ phat o ∧ phat o ≤ u)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hdm : Measurable d.1) (hem : Measurable e.1) (hdK : d.2=0) (heK : e.2=0)
    (hdB : ∀ o,|d.1 o| ≤ B) (heB : ∀ o,|e.1 o| ≤ B)
    (hdControl : ∀ z y,d.1 (z,(true,y))=0) (heControl : ∀ z y,e.1 (z,(true,y))=0) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat rModel (l/2) (2*u)) attTargetLaw
    let pHat := fun o : (X × PUnit.{v+1}) × (Bool × Bool) => phat (o.1.1,o.2)
    ∃ ct : ℝ,0 < ct ∧ ct ≤ 1/2 ∧ ∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (modulateRaw ψ d) →
      RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) (modulateRaw ψ e) →
      PresentedRectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
        {h | ∀ o,l/2 ≤ h o ∧ h o ≤ 2*u} model (liftAbsentLaw P) Qhat pHat qhat
        (modulateRaw ψ d) (modulateRaw ψ e) ct ct ∧
      ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
        densityDistance ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
          (Definitions.twoParameterDensity pHat (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t) pHat ≤ ENNReal.ofReal rReg ∧
        densityDistance (μX.prod (Measure.count : Measure PUnit.{v+1}))
          (Definitions.twoParameterDensity qhat (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t) qhat ≤ ENNReal.ofReal rReg := by
  dsimp only
  let μ := μX.prod (Measure.count : Measure (Bool × Bool))
  let μL := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ρ := min rModel rReg
  have hρ : 0 < ρ := lt_min hrModel hrReg
  let cap := min (l/2) ρ/(4*B)
  have hcap : 0 < cap := div_pos (lt_min (half_pos hl) hρ) (by positivity)
  let ct : ℝ := min (1/2) cap
  have hct : 0 < ct := lt_min (by norm_num) hcap
  refine ⟨ct,hct,min_le_left _ _,?_⟩
  intro ψ hψ hψBound hDC hEC
  let dg := fun o : X × (Bool × Bool) => (modulateRaw ψ d).1 ((o.1,PUnit.unit),o.2)
  let eg := fun o : X × (Bool × Bool) => (modulateRaw ψ e).1 ((o.1,PUnit.unit),o.2)
  have hDrop : Measurable (fun o : X × (Bool × Bool) => ((o.1,PUnit.unit),o.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hdLm : Measurable (modulateRaw ψ d).1 := (hψ.comp (measurable_fst.comp measurable_fst)).mul hdm
  have heLm : Measurable (modulateRaw ψ e).1 := (hψ.comp (measurable_fst.comp measurable_fst)).mul hem
  have hdgm : Measurable dg := hdLm.comp hDrop
  have hegm : Measurable eg := heLm.comp hDrop
  have hMul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ B) : |a*b| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hdLB : ∀ o,|(modulateRaw ψ d).1 o| ≤ B := fun o => hMul _ _ (hψBound o.1.1) (hdB o)
  have heLB : ∀ o,|(modulateRaw ψ e).1 o| ≤ B := fun o => hMul _ _ (hψBound o.1.1) (heB o)
  have hdgB : ∀ o,|dg o| ≤ B := fun o => hdLB ((o.1,PUnit.unit),o.2)
  have hegB : ∀ o,|eg o| ≤ B := fun o => heLB ((o.1,PUnit.unit),o.2)
  have hdLI : Integrable (modulateRaw ψ d).1 μL :=
    Integrable.of_bound hdLm.aestronglyMeasurable B (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hdLB o)
  have heLI : Integrable (modulateRaw ψ e).1 μL :=
    Integrable.of_bound heLm.aestronglyMeasurable B (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using heLB o)
  have hdgI : Integrable dg μ :=
    Integrable.of_bound hdgm.aestronglyMeasurable B (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hdgB o)
  have hegI : Integrable eg μ :=
    Integrable.of_bound hegm.aestronglyMeasurable B (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hegB o)
  have hd0 : (μ.withDensityᵥ dg) Set.univ=0 :=
    (joint_signed_mass_drop μX (Measure.count : Measure (Bool × Bool)) (modulateRaw ψ d).1 hdLI hdgI).symm.trans hDC.1
  have he0 : (μ.withDensityᵥ eg) Set.univ=0 :=
    (joint_signed_mass_drop μX (Measure.count : Measure (Bool × Bool)) (modulateRaw ψ e).1 heLI hegI).symm.trans hEC.1
  have hdC : ∀ o : X × (Bool × Bool),o.2.1=true → dg o=0 := by
    rintro ⟨x,D,Y⟩ hD
    change D=true at hD
    subst D
    simp only [dg,modulateRaw,hdControl,mul_zero]
  have heC : ∀ o : X × (Bool × Bool),o.2.1=true → eg o=0 := by
    rintro ⟨x,D,Y⟩ hD
    change D=true at hD
    subst D
    simp only [eg,modulateRaw,heControl,mul_zero]
  have hdK0 : (modulateRaw ψ d).2=0 := by ext z;simp [modulateRaw,hdK]
  have heK0 : (modulateRaw ψ e).2=0 := by ext z;simp [modulateRaw,heK]
  have hQCurve (s t : ℝ) : Definitions.twoParameterDensity qhat (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t=qhat := by
    funext z
    simp [Definitions.twoParameterDensity,hdK0,heK0]
  have hBounds (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
      ∀ o,l/2 ≤ Definitions.twoParameterDensity (fun o => phat (o.1.1,o.2)) (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t o ∧
        Definitions.twoParameterDensity (fun o => phat (o.1.1,o.2)) (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t o ≤ 2*u ∧
        |Definitions.twoParameterDensity (fun o => phat (o.1.1,o.2)) (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t o-phat (o.1.1,o.2)| ≤ ρ := by
    intro o
    exact AteDirectionFeasibilityComponents.two_parameter_density_box l u ρ B _ _ _ s t hl hρ hB
      (hpBox (o.1.1,o.2)) (hdLB o) (heLB o) (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  have hDist (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
      densityDistance μL (Definitions.twoParameterDensity (fun o => phat (o.1.1,o.2)) (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t)
        (fun o => phat (o.1.1,o.2)) ≤ ENNReal.ofReal rReg :=
    (AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μL _ _ ρ
      (ae_of_all _ fun o => (hBounds s t hs ht o).2.2)).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hDistQ (s t : ℝ) : densityDistance (μX.prod (Measure.count : Measure PUnit.{v+1}))
      (Definitions.twoParameterDensity qhat (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t) qhat ≤ ENNReal.ofReal rReg := by
    rw [hQCurve]
    change eLpNorm (fun z => qhat z-qhat z) ⊤ _ ≤ _
    simp only [sub_self]
    change eLpNorm (0 : X × PUnit.{v+1} → ℝ) ⊤ _ ≤ _
    rw [eLpNorm_zero]
    exact bot_le
  constructor
  · intro s t hs ht
    obtain ⟨R,hMem,hTarget,_hRestr,_hSigned,hRep,_hDist⟩ := AttFlatFeasibilityComponents.control_rectangle_endpoint
      μX P phat dg eg hp hdgm hdgI hegm hegI hd0 he0 hdC heC hTreated l u ρ B hl hρ hB
      (ae_of_all _ hpBox) (ae_of_all _ hdgB) (ae_of_all _ hegB) s t
      (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
    have hMemLarge : R ∈ applicationLawClass μ (fun _ => True) phat rModel (l/2) (2*u) := by
      obtain ⟨f,hf,hr,hDistR,hBox⟩ := hMem
      exact ⟨f,hf,hr,hDistR.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)),hBox⟩
    have hModel : (liftAbsentLaw R,Qhat) ∈ absentModel (applicationLawClass μ (fun _ => True) phat rModel (l/2) (2*u)) attTargetLaw := by
      refine ⟨R,hMemLarge,rfl,?_⟩
      rw [hQhat,hTarget]
    have hRepLift := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) R _ hRep
    have hRaw : (fun o : (X × PUnit.{v+1}) × (Bool × Bool) => Definitions.twoParameterDensity phat dg eg s t (o.1.1,o.2))=
        Definitions.twoParameterDensity (fun o => phat (o.1.1,o.2)) (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t := by
      funext o
      rcases o with ⟨⟨x,a⟩,w⟩
      cases a
      rfl
    rw [hRaw] at hRepLift
    have hBaseLift := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) P phat hp
    refine ⟨liftAbsentLaw R,Qhat,represented_two_parameter_signed μL _ _ _ _ _ s t hBaseLift hRepLift hdLI heLI,?_,?_⟩
    · simp only [hdK0,heK0,withDensityᵥ_zero,smul_zero,add_zero]
    · rw [hQCurve]
      exact raw_lifted_admissible μX _ _ _ _ _ _ _ hModel hRepLift hq
        (fun o => ⟨(hBounds s t hs ht o).1,(hBounds s t hs ht o).2.1⟩)
  · intro s t hs ht
    exact ⟨hDist s t hs ht,hDistQ s t⟩

/-- Assume [positivity of `ct`](hyp:hct); [the quantified bounds `∀ (ψ : Z₁ → ℝ), Measurable ψ → (∀ (x : Z₁), |ψ x| ≤ 1) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d) → PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d) (modulateRaw ψ d) ct ct`](hyp:hRect). Then [Actual self-pair presented rectangles imply the original modulation path atom with the same positive cap](goal).

In notation: `Assumptions.Z1ModulationPath μ₁ μ₂ μW model P Q d.1 d.2`. -/
lemma modulation_path_of_self_rectangles {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W)
    (ct : ℝ) (hct : 0 < ct)
    (hRect : ∀ ψ : Z₁ → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d) →
      PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d) (modulateRaw ψ d) ct ct) :
    Assumptions.Z1ModulationPath μ₁ μ₂ μW model P Q d.1 d.2 := by
  refine ⟨ct,hct,?_⟩
  intro ψ hψ hBound
  dsimp only
  intro hG0 hK0 t ht
  have hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d) := ⟨hG0,hK0⟩
  obtain ⟨R,S,hR,hS,hAd⟩ := hRect ψ hψ hBound hCenter t 0 ht (by simpa using hct.le)
  exact ⟨R,S,by simpa only [modulateRaw,zero_smul,add_zero] using hR,
    by simpa only [modulateRaw,zero_smul,add_zero] using hS,hAd.1⟩

/-- Assume [the density representation `RepresentsDensity ((μ₁.prod μ₂).prod μW) P p`](hyp:hp), and [the density representation `RepresentsDensity ((μ₁.prod μ₂).prod μW) P (pSel P)`](hyp:hpBase), and [the quantified membership and closure requirements `∀ R S,(R,S) ∈ model → RepresentsDensity ((μ₁.prod μ₂).prod μW) R (pSel R)`](hyp:hpAll), and [the identity `d.2=0`](hyp:hdK), and [positivity `0 < ct`](hyp:hct), and [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d d ct ct`)](hyp:hRect), and [the quantified bounds and implications `∀ t : ℝ,|t| ≤ ct → densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.twoParameterDensity p d.1 d.1 t 0) p ≤ ENNReal.ofReal r`](hyp:hDist). Then [A fixed-target presented rectangle gives the original joint local path for actual law selectors by density uniqueness,without identifying selected versions pointwise](goal).

The conclusion in notation is `Assumptions.JointDirectionLocalPath ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pSel qSel model P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)`. -/
lemma fixed_target_joint_path_of_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pSel : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qSel : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hpBase : RepresentsDensity ((μ₁.prod μ₂).prod μW) P (pSel P))
    (hpAll : ∀ R S,(R,S) ∈ model → RepresentsDensity ((μ₁.prod μ₂).prod μW) R (pSel R))
    (d : RawDirection (Z₁ × Z₂) W) (hdK : d.2=0) (ct r : ℝ) (hct : 0 < ct)
    (hRect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d d ct ct)
    (hDist : ∀ t : ℝ,|t| ≤ ct → densityDistance ((μ₁.prod μ₂).prod μW)
      (Definitions.twoParameterDensity p d.1 d.1 t 0) p ≤ ENNReal.ofReal r) :
    Assumptions.JointDirectionLocalPath ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pSel qSel model P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2) := by
  refine ⟨ct,hct,?_⟩
  intro t ht
  obtain ⟨R,S,hR,hS,hAd⟩ := hRect t 0 ht (by simpa using hct.le)
  have hSQ : S=Q := Case1FeasibilityComponents.probability_eq_of_signed _ _ (by
    simpa only [hdK,withDensityᵥ_zero,smul_zero,add_zero] using hS)
  subst S
  have hAEEnd : pSel R =ᵐ[(μ₁.prod μ₂).prod μW] Definitions.twoParameterDensity p d.1 d.1 t 0 :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ R _ (hpAll R Q hAd.1)).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ R _ hAd.2.1)
  have hAEBase : pSel P =ᵐ[(μ₁.prod μ₂).prod μW] p :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P _ hpBase).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P _ hp)
  have hDistP : densityDistance ((μ₁.prod μ₂).prod μW) (pSel R) (pSel P) < ⊤ :=
    (eLpNorm_congr_ae (hAEEnd.sub hAEBase)).trans_lt ((hDist t ht).trans_lt ENNReal.ofReal_lt_top)
  have hDistQ : densityDistance (μ₁.prod μ₂) (qSel Q) (qSel Q) < ⊤ := by
    change eLpNorm (fun z => qSel Q z-qSel Q z) ⊤ _ < ⊤
    simp only [sub_self]
    change eLpNorm (0 : Z₁ × Z₂ → ℝ) ⊤ _ < ⊤
    rw [eLpNorm_zero]
    exact ENNReal.zero_lt_top
  exact ⟨R,Q,by simpa only [zero_smul,add_zero] using hR,
    by simpa only [zero_smul,add_zero] using hS,hAd.1,hDistP,hDistQ⟩

/-- Assume [`phat` represents the density of `P` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hp); [`Qhat` equals `liftAbsentTarget (attTargetLaw P)`](hyp:hQhat); [`qhat` represents the density of `Qhat` relative to `(μX.prod (Measure.count : Measure PUnit.{v+1}))`](hyp:hq); [`(P : Measure (X × (Bool × Bool))) {o | o.2.1=true}` is positive](hyp:hTreated); [`l` is positive](hyp:hl); [`r` is positive](hyp:hr); [`B` is positive](hyp:hB); [for every `o`, `l` is at most `phat o` and `phat o` is at most `u`](hyp:hpBox); [`d.1` is measurable](hyp:hdm); [`d.2` equals `0`](hyp:hdK); [for every `o`, `|d.1 o|` is at most `B`](hyp:hdB); [for every `z y`, `d.1 (z,(true,y))` equals `0`](hyp:hdControl). Then [Every bounded control-only raw profile has the original uniform centered-modulation path in the full lifted ATT model](goal). -/
lemma bounded_control_lifted_modulation_path {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=liftAbsentTarget (attTargetLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (hTreated : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true})
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ o,l ≤ phat o ∧ phat o ≤ u)
    (d : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hdm : Measurable d.1) (hdK : d.2=0) (hdB : ∀ o,|d.1 o| ≤ B)
    (hdControl : ∀ z y,d.1 (z,(true,y))=0) :
    Assumptions.Z1ModulationPath μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r (l/2) (2*u)) attTargetLaw) (liftAbsentLaw P) Qhat d.1 d.2 := by
  obtain ⟨ct,hct,_hHalf,hData⟩ := bounded_control_lifted_modulation_rectangle μX P phat hp Qhat qhat hQhat hq
    hTreated l u r r B hl hr hr hB hpBox d d hdm hdm hdK hdK hdB hdB hdControl hdControl
  exact modulation_path_of_self_rectangles μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
    _ _ (liftAbsentLaw P) Qhat (fun o => phat (o.1.1,o.2)) qhat d ct hct
    (fun ψ hψ hB hC => (hData ψ hψ hB hC hC).1)

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the identity `Qhat=liftAbsentTarget (attTargetLaw P)`](hyp:hQhat), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat`](hyp:hq), and [positivity `0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true}`](hyp:hTreated), and [positivity `0 < l`](hyp:hl), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [the quantified bounds and implications `∀ o,l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox), and [measurability of `d.1`](hyp:hdm), and [the identity `d.2=0`](hyp:hdK), and [the quantified bounds and implications `∀ o,|d.1 o| ≤ B`](hyp:hdB), and [the quantified identities and implications `∀ z y,d.1 (z,(true,y))=0`](hyp:hdControl), and [zero integral of both raw direction densities (`RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) d`)](hyp:hCenter). Then [A centered bounded control-only raw profile has the original actual joint local path with original anchored and target selectors on the full lifted ATT model](goal).

The conclusion in notation is `Assumptions.JointDirectionLocalPath ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) (absentPresentation μX Measure.count (fun x => True) P phat) (applicationDensity (μX.prod Measure.count) fun x => True) (absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r (l / 2) (2 * u)) attTargetLaw) (liftAbsentLaw P) Qhat (((μX.prod Measure.count).prod Measure.count).withDensityᵥ d.1) ((μX.prod Measure.count).withDensityᵥ d.2)`. -/
lemma bounded_control_lifted_joint_path {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=liftAbsentTarget (attTargetLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (hTreated : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true})
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ o,l ≤ phat o ∧ phat o ≤ u)
    (d : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hdm : Measurable d.1) (hdK : d.2=0) (hdB : ∀ o,|d.1 o| ≤ B)
    (hdControl : ∀ z y,d.1 (z,(true,y))=0)
    (hCenter : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) d) :
    Assumptions.JointDirectionLocalPath
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1}))
      (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat)
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True))
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r (l/2) (2*u)) attTargetLaw) (liftAbsentLaw P) Qhat
      (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ d.1)
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ d.2) := by
  obtain ⟨ct,hct,_hHalf,hData⟩ := bounded_control_lifted_modulation_rectangle μX P phat hp Qhat qhat hQhat hq
    hTreated l u r r B hl hr hr hB hpBox d d hdm hdm hdK hdK hdB hdB hdControl hdControl
  have hOne : modulateRaw (fun _ : X => (1 : ℝ)) d=d := by
    apply Prod.ext <;> funext z <;> simp [modulateRaw]
  have hCenterOne : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      (modulateRaw (fun _ : X => (1 : ℝ)) d) := by rw [hOne];exact hCenter
  have hRectData := hData (fun _ => 1) measurable_const (fun _ => by norm_num) hCenterOne hCenterOne
  rw [hOne] at hRectData
  have hBase := AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) P phat hp
  have hBaseSel := AttPresentationComponents.absent_presentation_represents μX (Measure.count : Measure (Bool × Bool))
    (fun _ => True) P phat hp P phat hp
  apply fixed_target_joint_path_of_rectangle μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
    _ _ (liftAbsentLaw P) Qhat _ _ (fun o => phat (o.1.1,o.2)) qhat hBase hBaseSel
    (fun R S hRS => (AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (l/2) (2*u) (half_pos hl) R S hRS).2.1)
    d hdK ct r hct hRectData.1
  intro t ht
  exact (hRectData.2 t 0 ht (by simpa using hct.le)).1

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat`](hyp:hp), and [the identity `Qhat=liftAbsentTarget (attTargetLaw P)`](hyp:hQhat), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat`](hyp:hq), and [positivity `0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true}`](hyp:hTreated), and [positivity `0 < l`](hyp:hl), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [the quantified bounds and implications `∀ o,l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox), and [measurability of `d.1`](hyp:hdm), and [the identity `d.2=0`](hyp:hdK), and [the quantified bounds and implications `∀ o,|d.1 o| ≤ B`](hyp:hdB), and [the quantified identities and implications `∀ z y,d.1 (z,(true,y))=0`](hyp:hdControl), and [zero integral of both raw direction densities (`RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) d`)](hyp:hCenter), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure PUnit.{v+1}))) d`)](hyp:hFinite). Then [The bounded centered control-supported direction is both a joint perturbation of the lifted ATT model and uniformly feasible under every unit-bounded measurable covariate modulation that centers both signed components](goal).

Genuine finite reference gauges and centering supply BOTH complete original joint perturbation and uniform modulation feasibility for any bounded control-only raw profile.

The conclusion in notation is `Definitions.JointPerturbation ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) (absentPresentation μX Measure.count (fun x => True) P phat) (applicationDensity (μX.prod Measure.count) fun x => True) (absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r (l / 2) (2 * u)) attTargetLaw) (liftAbsentLaw P) Qhat (((μX.prod Measure.count).prod Measure.count).withDensityᵥ d.1) ((μX.prod Measure.count).withDensityᵥ d.2) ∧ Assumptions.Z1ModulationPath μX Measure.count Measure.count (absentModel (applicationLawClass (μX.prod Measure.count) (fun x => True) phat r (l / 2) (2 * u)) attTargetLaw) (liftAbsentLaw P) Qhat d.1 d.2`. -/
lemma bounded_control_lifted_joint_perturbation_and_modulation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (Qhat : ProbabilityMeasure (X × PUnit.{v+1})) (qhat : X × PUnit.{v+1} → ℝ)
    (hQhat : Qhat=liftAbsentTarget (attTargetLaw P))
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) Qhat qhat)
    (hTreated : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true})
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ o,l ≤ phat o ∧ phat o ≤ u)
    (d : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hdm : Measurable d.1) (hdK : d.2=0) (hdB : ∀ o,|d.1 o| ≤ B)
    (hdControl : ∀ z y,d.1 (z,(true,y))=0)
    (hCenter : RawCentered μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) d)
    (hFinite : FiniteRawDirection
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1}))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure PUnit.{v+1}))) d) :
    Definitions.JointPerturbation
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1}))
      (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat)
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True))
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r (l/2) (2*u)) attTargetLaw) (liftAbsentLaw P) Qhat
      (((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ d.1)
      ((μX.prod (Measure.count : Measure PUnit.{v+1})).withDensityᵥ d.2) ∧
    Assumptions.Z1ModulationPath μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r (l/2) (2*u)) attTargetLaw) (liftAbsentLaw P) Qhat d.1 d.2 := by
  have hDensity := AteRawDirectionComponents.finite_gauge_direction_mass_density
    ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
    (μX.prod (Measure.count : Measure PUnit.{v+1})) d hFinite hCenter.1 hCenter.2
  have hPath := bounded_control_lifted_joint_path μX P phat hp Qhat qhat hQhat hq hTreated l u r B hl hr hB
    hpBox d hdm hdK hdB hdControl hCenter
  have hMod := bounded_control_lifted_modulation_path μX P phat hp Qhat qhat hQhat hq hTreated l u r B hl hr hB
    hpBox d hdm hdK hdB hdControl
  exact ⟨⟨hDensity,hPath⟩,hMod⟩

end Papers.GeneralFunctional.AttLiftedFeasibilityComponents
