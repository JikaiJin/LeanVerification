module
public import Papers.GeneralFunctional.AteDirectionFeasibilityComponents
public import Papers.GeneralFunctional.AttControlPreservationComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttFlatFeasibilityComponents

/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p`](hyp:hp), and [measurability of `g`](hyp:hgm), and [integrability expressed by `Integrable g (μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hgi), and [measurability of `h`](hyp:hhm), and [integrability expressed by `Integrable h (μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hhi), and [the identity `((μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g) Set.univ=0`](hyp:hg0), and [the identity `((μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ h) Set.univ=0`](hyp:hh0), and [the quantified identities and implications `∀ o,o.2.1=true → g o=0`](hyp:hgControl), and [the quantified identities and implications `∀ o,o.2.1=true → h o=0`](hyp:hhControl), and [positivity `0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true}`](hyp:hP), and [positivity `0 < l`](hyp:hl), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [the almost-everywhere bounds `∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),l ≤ p o ∧ p o ≤ u`](hyp:hpBox), and [the almost-everywhere bounds `∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),|g o| ≤ B`](hyp:hgB), and [the almost-everywhere bounds `∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),|h o| ≤ B`](hyp:hhB), and [the quantitative bound `|s| ≤ min (l/2) r/(4*B)`](hyp:hs), and [the quantitative bound `|t| ≤ min (l/2) r/(4*B)`](hyp:ht). Then [Constructs actual full local-model probability endpoints from centered bounded control-only profiles, retaining exact signed densities and the entire treated restriction and actual ATT target law](goal).

The conclusion in notation is `∃ R ∈ applicationLawClass (μX.prod Measure.count) (fun x => True) p r (l / 2) (2 * u), attTargetLaw P = attTargetLaw R ∧ (↑P).restrict {o | o.2.1 = true} = (↑R).restrict {o | o.2.1 = true} ∧ (↑R).toSignedMeasure = (↑P).toSignedMeasure + s • (μX.prod Measure.count).withDensityᵥ g + t • (μX.prod Measure.count).withDensityᵥ h ∧ RepresentsDensity (μX.prod Measure.count) R (Definitions.twoParameterDensity p g h s t) ∧ densityDistance (μX.prod Measure.count) (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal r`. -/
lemma control_rectangle_endpoint {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × (Bool × Bool)))
    (p g h : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hgm : Measurable g) (hgi : Integrable g (μX.prod (Measure.count : Measure (Bool × Bool))))
    (hhm : Measurable h) (hhi : Integrable h (μX.prod (Measure.count : Measure (Bool × Bool))))
    (hg0 : ((μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g) Set.univ=0)
    (hh0 : ((μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ h) Set.univ=0)
    (hgControl : ∀ o,o.2.1=true → g o=0) (hhControl : ∀ o,o.2.1=true → h o=0)
    (hP : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true})
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),l ≤ p o ∧ p o ≤ u)
    (hgB : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),|g o| ≤ B)
    (hhB : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),|h o| ≤ B)
    (s t : ℝ) (hs : |s| ≤ min (l/2) r/(4*B)) (ht : |t| ≤ min (l/2) r/(4*B)) :
    ∃ R : ProbabilityMeasure (X × (Bool × Bool)),
      R ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) p r (l/2) (2*u) ∧
      attTargetLaw P=attTargetLaw R ∧
      (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
        (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true} ∧
      (R : Measure (X × (Bool × Bool))).toSignedMeasure=
        (P : Measure (X × (Bool × Bool))).toSignedMeasure+
          s • (μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ g+
          t • (μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ h ∧
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) R (Definitions.twoParameterDensity p g h s t) ∧
      densityDistance (μX.prod (Measure.count : Measure (Bool × Bool))) (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal r := by
  let μ := μX.prod (Measure.count : Measure (Bool × Bool))
  have hBounds : ∀ᵐ o ∂μ,l/2 ≤ Definitions.twoParameterDensity p g h s t o ∧
      Definitions.twoParameterDensity p g h s t o ≤ 2*u ∧
      |Definitions.twoParameterDensity p g h s t o-p o| ≤ r := by
    filter_upwards [hpBox,hgB,hhB] with o ho hgo hho
    exact AteDirectionFeasibilityComponents.two_parameter_density_box l u r B (p o) (g o) (h o) s t
      hl hr hB ho hgo hho hs ht
  obtain ⟨R,hR,hRep⟩ := AteDirectionFeasibilityComponents.two_parameter_probability μ P p g h hp
    hgm hgi hhm hhi hg0 hh0 s t (hBounds.mono fun _ ho => (half_pos hl).le.trans ho.1)
  have hDist : densityDistance μ (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal r :=
    AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μ _ _ r (hBounds.mono fun _ ho => ho.2.2)
  have hEvent : MeasurableSet {o : X × (Bool × Bool) | o.2.1=true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  have hRestr : (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
      (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true} := by
    apply AttLawComponents.represented_restrict_eq μ P R p _ hp hRep _ hEvent
    filter_upwards [ae_restrict_mem hEvent] with o ho
    simp only [Definitions.twoParameterDensity,hgControl o ho,hhControl o ho,mul_zero,add_zero]
  exact ⟨R,⟨_,hRep,True.intro,hDist,hBounds.mono fun _ ho => ⟨ho.1,ho.2.1⟩⟩,
    AttLawComponents.target_eq_of_treated_restrict_eq P R hP hRestr,hRestr,hR,hRep,hDist⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint bounded_control_modulation_rectangle in AttFlatFeasibilityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P p`)](hyp:hp); [measurability (`Measurable g`)](hyp:hgm); [absolute integrability (`Integrable g (μX.prod Measure.count)`)](hyp:hgi); [measurability (`Measurable h`)](hyp:hhm); [absolute integrability (`Integrable h (μX.prod Measure.count)`)](hyp:hhi); [the pointwise identities or nonvanishing requirements `∀ (o : X × Bool × Bool), o.2.1 = true → g o = 0`](hyp:hgControl); [the pointwise identities or nonvanishing requirements `∀ (o : X × Bool × Bool), o.2.1 = true → h o = 0`](hyp:hhControl); [positivity of `↑P {o | o.2.1 = true}`](hyp:hP); [positivity of `l`](hyp:hl); [positivity of `r`](hyp:hr); [positivity of `B`](hyp:hB); [the almost-everywhere bounds `∀ᵐ (o : X × Bool × Bool) ∂μX.prod Measure.count, l ≤ p o ∧ p o ≤ u`](hyp:hpBox); [the almost-everywhere bounds `∀ᵐ (o : X × Bool × Bool) ∂μX.prod Measure.count, |g o| ≤ B`](hyp:hgB); [the almost-everywhere bounds `∀ᵐ (o : X × Bool × Bool) ∂μX.prod Measure.count, |h o| ≤ B`](hyp:hhB). Then [Provides one positive explicit time cap before all bounded measurable centered covariate modulations, with actual full local-model endpoints and exact preservation of the entire treated law](goal). -/
lemma bounded_control_modulation_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure (X × (Bool × Bool)))
    (p g h : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hgm : Measurable g) (hgi : Integrable g (μX.prod (Measure.count : Measure (Bool × Bool))))
    (hhm : Measurable h) (hhi : Integrable h (μX.prod (Measure.count : Measure (Bool × Bool))))
    (hgControl : ∀ o,o.2.1=true → g o=0) (hhControl : ∀ o,o.2.1=true → h o=0)
    (hP : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1=true})
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),l ≤ p o ∧ p o ≤ u)
    (hgB : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),|g o| ≤ B)
    (hhB : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),|h o| ≤ B) :
    ∃ ct : ℝ,0 < ct ∧ ct=min (l/2) r/(4*B) ∧
    ∀ ψ : X → ℝ,Measurable ψ → (∀ x,|ψ x| ≤ 1) →
      ((μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ (fun o => ψ o.1*g o)) Set.univ=0 →
      ((μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ (fun o => ψ o.1*h o)) Set.univ=0 →
    ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
    ∃ R : ProbabilityMeasure (X × (Bool × Bool)),
      R ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) p r (l/2) (2*u) ∧
      attTargetLaw P=attTargetLaw R ∧
      (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true}=
        (R : Measure (X × (Bool × Bool))).restrict {o | o.2.1=true} ∧
      (R : Measure (X × (Bool × Bool))).toSignedMeasure=
        (P : Measure (X × (Bool × Bool))).toSignedMeasure+
          s • (μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ (fun o => ψ o.1*g o)+
          t • (μX.prod (Measure.count : Measure (Bool × Bool))).withDensityᵥ (fun o => ψ o.1*h o) ∧
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) R (Definitions.twoParameterDensity p (fun o => ψ o.1*g o) (fun o => ψ o.1*h o) s t) ∧
      densityDistance (μX.prod (Measure.count : Measure (Bool × Bool))) (Definitions.twoParameterDensity p (fun o => ψ o.1*g o) (fun o => ψ o.1*h o) s t) p ≤ ENNReal.ofReal r := by
  refine ⟨min (l/2) r/(4*B),div_pos (lt_min (half_pos hl) hr) (by positivity),rfl,?_⟩
  intro ψ hψ hψBound hg0 hh0 s t hs ht
  have hmg : Measurable (fun o : X × (Bool × Bool) => ψ o.1*g o) := (hψ.comp measurable_fst).mul hgm
  have hmh : Measurable (fun o : X × (Bool × Bool) => ψ o.1*h o) := (hψ.comp measurable_fst).mul hhm
  have hig : Integrable (fun o : X × (Bool × Bool) => ψ o.1*g o) (μX.prod (Measure.count : Measure (Bool × Bool))) := by
    apply hgi.bdd_mul (c := 1) (hψ.comp measurable_fst).aestronglyMeasurable
    exact ae_of_all _ fun o => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hψBound o.1
  have hih : Integrable (fun o : X × (Bool × Bool) => ψ o.1*h o) (μX.prod (Measure.count : Measure (Bool × Bool))) := by
    apply hhi.bdd_mul (c := 1) (hψ.comp measurable_fst).aestronglyMeasurable
    exact ae_of_all _ fun o => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hψBound o.1
  have hMul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ B) : |a*b| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  exact control_rectangle_endpoint μX P p _ _ hp hmg hig hmh hih hg0 hh0
    (fun o ho => by rw [hgControl o ho,mul_zero])
    (fun o ho => by rw [hhControl o ho,mul_zero]) hP l u r B hl hr hB hpBox
    (hgB.mono fun o ho => hMul _ _ (hψBound o.1) ho)
    (hhB.mono fun o ho => hMul _ _ (hψBound o.1) ho) s t hs ht

end Papers.GeneralFunctional.AttFlatFeasibilityComponents
