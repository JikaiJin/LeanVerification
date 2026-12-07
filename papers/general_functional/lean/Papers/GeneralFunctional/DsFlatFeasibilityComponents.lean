module
public import Papers.GeneralFunctional.AteDirectionFeasibilityComponents
public import Papers.GeneralFunctional.DsRieszComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Papers.GeneralFunctional.DsFlatFeasibilityComponents

/-- With [`p` representing the density of `P` relative to `(μ.prod Measure.count)`](hyp:hp); [measurability of `g`](hyp:hgm); [absolute integrability of `g` under `(μ.prod Measure.count)`](hyp:hgi); [measurability of `h`](hyp:hhm); [absolute integrability of `h` under `(μ.prod Measure.count)`](hyp:hhi); [the equality `((μ.prod Measure.count).withDensityᵥ g) univ = 0`](hyp:hg0); [the equality `((μ.prod Measure.count).withDensityᵥ h) univ = 0`](hyp:hh0); [strict positivity of `l`](hyp:hl); [strict positivity of `r`](hyp:hr); [strict positivity of `B`](hyp:hB); [for almost every `o` under `μ.prod Measure.count`, the bound `l ≤ p o` and the bound `p o ≤ u`](hyp:hpBox); [for almost every `o` under `μ.prod Measure.count`, the bound `|g o| ≤ B`](hyp:hgB); [for almost every `o` under `μ.prod Measure.count`, the bound `|h o| ≤ B`](hyp:hhB); [the bound `|s| ≤ min (l / 2) r / (4 * B)`](hyp:hs); [the bound `|t| ≤ min (l / 2) r / (4 * B)`](hyp:ht), [Centered integrable joint profiles and the original AE anchor box produce actual normalized probability endpoints inside the full local law class with exact signed and raw density identities](goal). -/
lemma joint_rectangle_endpoint {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (P : ProbabilityMeasure (Z × Bool))
    (p g h : Z × Bool → ℝ) (hp : RepresentsDensity (μ.prod (Measure.count : Measure Bool)) P p)
    (hgm : Measurable g) (hgi : Integrable g (μ.prod (Measure.count : Measure Bool)))
    (hhm : Measurable h) (hhi : Integrable h (μ.prod (Measure.count : Measure Bool)))
    (hg0 : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g) Set.univ=0)
    (hh0 : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h) Set.univ=0)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u)
    (hgB : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|g o| ≤ B)
    (hhB : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|h o| ≤ B)
    (s t : ℝ) (hs : |s| ≤ min (l/2) r/(4*B)) (ht : |t| ≤ min (l/2) r/(4*B)) :
    ∃ R : ProbabilityMeasure (Z × Bool),
      R ∈ applicationLawClass (μ.prod (Measure.count : Measure Bool)) (fun _ => True) p r (l/2) (2*u) ∧
      (R : Measure (Z × Bool)).toSignedMeasure=(P : Measure (Z × Bool)).toSignedMeasure+
        s • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ g+t • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ h ∧
      RepresentsDensity (μ.prod (Measure.count : Measure Bool)) R (Definitions.twoParameterDensity p g h s t) ∧
      densityDistance (μ.prod (Measure.count : Measure Bool)) (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal r := by
  have hBounds : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),l/2 ≤ Definitions.twoParameterDensity p g h s t o ∧
      Definitions.twoParameterDensity p g h s t o ≤ 2*u ∧ |Definitions.twoParameterDensity p g h s t o-p o| ≤ r := by
    filter_upwards [hpBox,hgB,hhB] with o ho hgo hho
    exact AteDirectionFeasibilityComponents.two_parameter_density_box l u r B (p o) (g o) (h o) s t hl hr hB ho hgo hho hs ht
  obtain ⟨R,hR,hRep⟩ := AteDirectionFeasibilityComponents.two_parameter_probability _ P p g h hp hgm hgi hhm hhi hg0 hh0 s t
    (hBounds.mono fun _ ho => (half_pos hl).le.trans ho.1)
  have hDist := AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound
    (μ.prod (Measure.count : Measure Bool)) _ _ r (hBounds.mono fun _ ho => ho.2.2)
  exact ⟨R,⟨_,hRep,True.intro,hDist,hBounds.mono fun _ ho => ⟨ho.1,ho.2.1⟩⟩,hR,hRep,hDist⟩

/-- Assume [the identity `Q=trainingMarginal P`](hyp:hQ), and [the density representation `RepresentsDensity μ Q q`](hyp:hq), and [measurability of `k`](hyp:hkM), and [measurability of `j`](hyp:hjM), and [integrability expressed by `Integrable k μ`](hyp:hkI), and [integrability expressed by `Integrable j μ`](hyp:hjI), and [the identity `((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g).map Prod.fst=μ.withDensityᵥ k`](hyp:hG), and [the identity `((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h).map Prod.fst=μ.withDensityᵥ j`](hyp:hH), and [the identity `(R : Measure (Z × Bool)).toSignedMeasure=(P : Measure (Z × Bool)).toSignedMeasure+ s • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ g+t • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ h`](hyp:hR), and [the density representation `RepresentsDensity (μ.prod (Measure.count : Measure Bool)) R (Definitions.twoParameterDensity p g h s t)`](hyp:hRepR). Then [The actual training marginal of a realized joint endpoint has the exact target signed path and raw affine density,without assuming target-density positivity](goal).

The conclusion in notation is `(↑(trainingMarginal R)).toSignedMeasure = (↑Q).toSignedMeasure + s • μ.withDensityᵥ k + t • μ.withDensityᵥ j ∧ RepresentsDensity μ (trainingMarginal R) (Definitions.twoParameterDensity q k j s t)`. -/
lemma target_rectangle_presentation {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ]
    (P R : ProbabilityMeasure (Z × Bool)) (Q : ProbabilityMeasure Z) (hQ : Q=trainingMarginal P)
    (p g h : Z × Bool → ℝ) (q k j : Z → ℝ)
    (hq : RepresentsDensity μ Q q) (hkM : Measurable k) (hjM : Measurable j)
    (hkI : Integrable k μ) (hjI : Integrable j μ)
    (hG : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g).map Prod.fst=μ.withDensityᵥ k)
    (hH : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h).map Prod.fst=μ.withDensityᵥ j)
    (s t : ℝ)
    (hR : (R : Measure (Z × Bool)).toSignedMeasure=(P : Measure (Z × Bool)).toSignedMeasure+
      s • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ g+t • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ h)
    (hRepR : RepresentsDensity (μ.prod (Measure.count : Measure Bool)) R (Definitions.twoParameterDensity p g h s t)) :
    (trainingMarginal R : Measure Z).toSignedMeasure=(Q : Measure Z).toSignedMeasure+s • μ.withDensityᵥ k+t • μ.withDensityᵥ j ∧
    RepresentsDensity μ (trainingMarginal R) (Definitions.twoParameterDensity q k j s t) := by
  have hS : (trainingMarginal R : Measure Z).toSignedMeasure=(Q : Measure Z).toSignedMeasure+s • μ.withDensityᵥ k+t • μ.withDensityᵥ j := by
    rw [← training_marginal_signed_map R,hR,VectorMeasure.map_add,VectorMeasure.map_add,
      VectorMeasure.map_smul,VectorMeasure.map_smul,training_marginal_signed_map P,hG,hH,← hQ]
  have hqI := DensityPresentationComponents.represented_density_integrable μ Q q hq
  have hRawM : Measurable (Definitions.twoParameterDensity q k j s t) :=
    (hq.1.add (hkM.const_mul s)).add (hjM.const_mul t)
  have hRawI : Integrable (Definitions.twoParameterDensity q k j s t) μ :=
    (hqI.add (hkI.const_mul s)).add (hjI.const_mul t)
  have hRawSigned : μ.withDensityᵥ (Definitions.twoParameterDensity q k j s t)=(trainingMarginal R : Measure Z).toSignedMeasure := by
    change μ.withDensityᵥ ((q+(fun z => s*k z))+(fun z => t*j z))=_
    rw [withDensityᵥ_add (hqI.add (hkI.const_mul s)) (hjI.const_mul t),withDensityᵥ_add hqI (hkI.const_mul s),
      Case1FeasibilityComponents.density_scale,Case1FeasibilityComponents.density_scale,
      DensityPresentationComponents.represented_density_signed μ Q q hq]
    exact hS.symm
  have hMarg := GeneralUpperBiasComponents.marginal_represents μ (Measure.count : Measure Bool) R _ hRepR
  have hMargI := DensityPresentationComponents.represented_density_integrable μ (trainingMarginal R) _ hMarg
  have hAE := hRawI.ae_eq_of_withDensityᵥ_eq hMargI
    (hRawSigned.trans (DensityPresentationComponents.represented_density_signed μ (trainingMarginal R) _ hMarg).symm)
  refine ⟨hS,hRawM,?_,?_⟩
  · filter_upwards [hAE,hMarg.2.1] with z hz hpos
    rw [hz]
    exact hpos
  · exact (withDensity_congr_ae (hAE.fun_comp ENNReal.ofReal)).trans hMarg.2.2


/-- Assume [absolute integrability (`Integrable g (μ.prod Measure.count)`)](hyp:hgI); [absolute integrability (`Integrable k μ`)](hyp:hkI); [the equality `((μ.prod Measure.count).withDensityᵥ g).map Prod.fst = μ.withDensityᵥ k`](hyp:hG); [absolute integrability (`Integrable (fun o => ψ o.1 * g o) (μ.prod Measure.count)`)](hyp:hModI). Then [A common bounded-integrable covariate modulation preserves the actual signed joint marginal relation to its physical target companion](goal).

In notation: `((μ.prod Measure.count).withDensityᵥ fun o => ψ o.1 * g o).map Prod.fst = μ.withDensityᵥ fun z => ψ z * k z`. -/
lemma signed_covariate_modulation {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (g : Z × Bool → ℝ) (k ψ : Z → ℝ)
    (hgI : Integrable g (μ.prod (Measure.count : Measure Bool))) (hkI : Integrable k μ)
    (hG : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g).map Prod.fst=μ.withDensityᵥ k)
    (hModI : Integrable (fun o => ψ o.1*g o) (μ.prod (Measure.count : Measure Bool))) :
    ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ (fun o => ψ o.1*g o)).map Prod.fst=
      μ.withDensityᵥ (fun z => ψ z*k z) := by
  have hAE : k =ᵐ[μ] (fun z => ∫ y : Bool,g (z,y) ∂Measure.count) :=
    hkI.ae_eq_of_withDensityᵥ_eq hgI.integral_prod_left
      (hG.symm.trans (NoShiftComponents.density_marginal μ (Measure.count : Measure Bool) g hgI))
  rw [NoShiftComponents.density_marginal μ (Measure.count : Measure Bool) _ hModI]
  apply WithDensityᵥEq.congr_ae
  filter_upwards [hAE] with z hz
  rw [integral_const_mul,hz]

/-- Assume [`Q` equals `trainingMarginal P`](hyp:hQ); [`p` represents the density of `P` relative to `(μ.prod (Measure.count : Measure Bool))`](hyp:hp); [`q` represents the density of `Q` relative to `μ`](hyp:hq); [`g` is measurable](hyp:hgm); [`g` is integrable under `(μ.prod (Measure.count : Measure Bool))`](hyp:hgi); [`h` is measurable](hyp:hhm); [`h` is integrable under `(μ.prod (Measure.count : Measure Bool))`](hyp:hhi); [`k` is measurable](hyp:hkM); [`k` is integrable under `μ`](hyp:hkI); [`j` is measurable](hyp:hjM); [`j` is integrable under `μ`](hyp:hjI); [`((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g).map Prod.fst` equals `μ.withDensityᵥ k`](hyp:hG); [`((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h).map Prod.fst` equals `μ.withDensityᵥ j`](hyp:hH); [`((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g) Set.univ` equals `0`](hyp:hg0); [`((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h) Set.univ` equals `0`](hyp:hh0); [`l` is positive](hyp:hl); [`r` is positive](hyp:hr); [`B` is positive](hyp:hB); [for almost every `o ∂μ.prod (Measure.count : Measure Bool)`, `l` is at most `p o` and `p o` is at most `u`](hyp:hpBox); [for almost every `o ∂μ.prod (Measure.count : Measure Bool)`, `|g o|` is at most `B`](hyp:hgB); [for almost every `o ∂μ.prod (Measure.count : Measure Bool)`, `|h o|` is at most `B`](hyp:hhB); [`|s|` is at most `min (l/2) r/(4*B)`](hyp:hs); [`|t|` is at most `min (l/2) r/(4*B)`](hyp:ht). Then [Constructs an actual coupled pair in the original full noShift model with BOTH signed identities and BOTH literal raw density presentations](goal). -/
lemma no_shift_rectangle_endpoint {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (P : ProbabilityMeasure (Z × Bool)) (Q : ProbabilityMeasure Z)
    (hQ : Q=trainingMarginal P) (p g h : Z × Bool → ℝ) (q k j : Z → ℝ)
    (hp : RepresentsDensity (μ.prod (Measure.count : Measure Bool)) P p) (hq : RepresentsDensity μ Q q)
    (hgm : Measurable g) (hgi : Integrable g (μ.prod (Measure.count : Measure Bool)))
    (hhm : Measurable h) (hhi : Integrable h (μ.prod (Measure.count : Measure Bool)))
    (hkM : Measurable k) (hkI : Integrable k μ) (hjM : Measurable j) (hjI : Integrable j μ)
    (hG : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g).map Prod.fst=μ.withDensityᵥ k)
    (hH : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h).map Prod.fst=μ.withDensityᵥ j)
    (hg0 : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g) Set.univ=0)
    (hh0 : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h) Set.univ=0)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u)
    (hgB : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|g o| ≤ B)
    (hhB : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|h o| ≤ B)
    (s t : ℝ) (hs : |s| ≤ min (l/2) r/(4*B)) (ht : |t| ≤ min (l/2) r/(4*B)) :
    ∃ (R : ProbabilityMeasure (Z × Bool)) (S : ProbabilityMeasure Z),
      (R,S) ∈ noShiftLocalModel (applicationLawClass (μ.prod (Measure.count : Measure Bool)) (fun _ => True) p r (l/2) (2*u)) ∧
      S=trainingMarginal R ∧
      (R : Measure (Z × Bool)).toSignedMeasure=(P : Measure (Z × Bool)).toSignedMeasure+
        s • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ g+t • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ h ∧
      (S : Measure Z).toSignedMeasure=(Q : Measure Z).toSignedMeasure+s • μ.withDensityᵥ k+t • μ.withDensityᵥ j ∧
      RepresentsDensity (μ.prod (Measure.count : Measure Bool)) R (Definitions.twoParameterDensity p g h s t) ∧
      RepresentsDensity μ S (Definitions.twoParameterDensity q k j s t) ∧
      densityDistance (μ.prod (Measure.count : Measure Bool)) (Definitions.twoParameterDensity p g h s t) p ≤ ENNReal.ofReal r := by
  obtain ⟨R,hLaw,hR,hRepR,hDist⟩ := joint_rectangle_endpoint μ P p g h hp hgm hgi hhm hhi hg0 hh0 l u r B hl hr hB hpBox hgB hhB s t hs ht
  obtain ⟨hS,hRepS⟩ := target_rectangle_presentation μ P R Q hQ p g h q k j hq hkM hjM hkI hjI hG hH s t hR hRepR
  exact ⟨R,trainingMarginal R,⟨hLaw,rfl⟩,rfl,hR,hS,hRepR,hRepS,hDist⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint bounded_no_shift_modulation_rectangle in DsFlatFeasibilityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the identity `Q=trainingMarginal P`](hyp:hQ), and [the density representation `RepresentsDensity (μ.prod (Measure.count : Measure Bool)) P p`](hyp:hp), and [the density representation `RepresentsDensity μ Q q`](hyp:hq), and [measurability of `g`](hyp:hgm), and [integrability expressed by `Integrable g (μ.prod (Measure.count : Measure Bool))`](hyp:hgi), and [measurability of `h`](hyp:hhm), and [integrability expressed by `Integrable h (μ.prod (Measure.count : Measure Bool))`](hyp:hhi), and [measurability of `k`](hyp:hkM), and [integrability expressed by `Integrable k μ`](hyp:hkI), and [measurability of `j`](hyp:hjM), and [integrability expressed by `Integrable j μ`](hyp:hjI), and [the identity `((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g).map Prod.fst=μ.withDensityᵥ k`](hyp:hG), and [the identity `((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h).map Prod.fst=μ.withDensityᵥ j`](hyp:hH), and [positivity `0 < l`](hyp:hl), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [the almost-everywhere bounds `∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u`](hyp:hpBox), and [the almost-everywhere bounds `∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|g o| ≤ B`](hyp:hgB), and [the almost-everywhere bounds `∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|h o| ≤ B`](hyp:hhB). Then [One positive explicit time cap before ALL centered bounded measurable modulations gives actual endpoints in the original full noShift model with exact joint and target paths](goal).

The conclusion in notation is `∃ ct, 0 < ct ∧ ct = min (l / 2) r / (4 * B) ∧ ∀ (ψ : Z → ℝ), Measurable ψ → (∀ (z : Z), |ψ z| ≤ 1) → ((μ.prod Measure.count).withDensityᵥ fun o => ψ o.1 * g o) Set.univ = 0 → ((μ.prod Measure.count).withDensityᵥ fun o => ψ o.1 * h o) Set.univ = 0 → ∀ (s t : ℝ), |s| ≤ ct → |t| ≤ ct → ∃ R S, (R, S) ∈ noShiftLocalModel (applicationLawClass (μ.prod Measure.count) (fun x => True) p r (l / 2) (2 * u)) ∧ S = trainingMarginal R ∧ ((↑R).toSignedMeasure = ((↑P).toSignedMeasure + s • (μ.prod Measure.count).withDensityᵥ fun o => ψ o.1 * g o) + t • (μ.prod Measure.count).withDensityᵥ fun o => ψ o.1 * h o) ∧ ((↑S).toSignedMeasure = ((↑Q).toSignedMeasure + s • μ.withDensityᵥ fun z => ψ z * k z) + t • μ.withDensityᵥ fun z => ψ z * j z) ∧ RepresentsDensity (μ.prod Measure.count) R (Definitions.twoParameterDensity p (fun o => ψ o.1 * g o) (fun o => ψ o.1 * h o) s t) ∧ RepresentsDensity μ S (Definitions.twoParameterDensity q (fun z => ψ z * k z) (fun z => ψ z * j z) s t) ∧ densityDistance (μ.prod Measure.count) (Definitions.twoParameterDensity p (fun o => ψ o.1 * g o) (fun o => ψ o.1 * h o) s t) p ≤ ENNReal.ofReal r`. -/
lemma bounded_no_shift_modulation_rectangle {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (P : ProbabilityMeasure (Z × Bool)) (Q : ProbabilityMeasure Z)
    (hQ : Q=trainingMarginal P) (p g h : Z × Bool → ℝ) (q k j : Z → ℝ)
    (hp : RepresentsDensity (μ.prod (Measure.count : Measure Bool)) P p) (hq : RepresentsDensity μ Q q)
    (hgm : Measurable g) (hgi : Integrable g (μ.prod (Measure.count : Measure Bool)))
    (hhm : Measurable h) (hhi : Integrable h (μ.prod (Measure.count : Measure Bool)))
    (hkM : Measurable k) (hkI : Integrable k μ) (hjM : Measurable j) (hjI : Integrable j μ)
    (hG : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ g).map Prod.fst=μ.withDensityᵥ k)
    (hH : ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ h).map Prod.fst=μ.withDensityᵥ j)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),l ≤ p o ∧ p o ≤ u)
    (hgB : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|g o| ≤ B)
    (hhB : ∀ᵐ o ∂μ.prod (Measure.count : Measure Bool),|h o| ≤ B) :
    ∃ ct : ℝ,0 < ct ∧ ct=min (l/2) r/(4*B) ∧
    ∀ ψ : Z → ℝ,Measurable ψ → (∀ z,|ψ z| ≤ 1) →
      ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ (fun o => ψ o.1*g o)) Set.univ=0 →
      ((μ.prod (Measure.count : Measure Bool)).withDensityᵥ (fun o => ψ o.1*h o)) Set.univ=0 →
    ∀ s t : ℝ,|s| ≤ ct → |t| ≤ ct →
    ∃ (R : ProbabilityMeasure (Z × Bool)) (S : ProbabilityMeasure Z),
      (R,S) ∈ noShiftLocalModel (applicationLawClass (μ.prod (Measure.count : Measure Bool)) (fun _ => True) p r (l/2) (2*u)) ∧
      S=trainingMarginal R ∧
      (R : Measure (Z × Bool)).toSignedMeasure=(P : Measure (Z × Bool)).toSignedMeasure+
        s • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ (fun o => ψ o.1*g o)+
        t • (μ.prod (Measure.count : Measure Bool)).withDensityᵥ (fun o => ψ o.1*h o) ∧
      (S : Measure Z).toSignedMeasure=(Q : Measure Z).toSignedMeasure+
        s • μ.withDensityᵥ (fun z => ψ z*k z)+t • μ.withDensityᵥ (fun z => ψ z*j z) ∧
      RepresentsDensity (μ.prod (Measure.count : Measure Bool)) R
        (Definitions.twoParameterDensity p (fun o => ψ o.1*g o) (fun o => ψ o.1*h o) s t) ∧
      RepresentsDensity μ S (Definitions.twoParameterDensity q (fun z => ψ z*k z) (fun z => ψ z*j z) s t) ∧
      densityDistance (μ.prod (Measure.count : Measure Bool))
        (Definitions.twoParameterDensity p (fun o => ψ o.1*g o) (fun o => ψ o.1*h o) s t) p ≤ ENNReal.ofReal r := by
  refine ⟨min (l/2) r/(4*B),div_pos (lt_min (half_pos hl) hr) (by positivity),rfl,?_⟩
  intro ψ hψ hψB hg0 hh0 s t hs ht
  have hgm' : Measurable (fun o : Z × Bool => ψ o.1*g o) := (hψ.comp measurable_fst).mul hgm
  have hhm' : Measurable (fun o : Z × Bool => ψ o.1*h o) := (hψ.comp measurable_fst).mul hhm
  have hgi' : Integrable (fun o => ψ o.1*g o) (μ.prod (Measure.count : Measure Bool)) := by
    apply hgi.bdd_mul (c := 1) (hψ.comp measurable_fst).aestronglyMeasurable
    exact ae_of_all _ fun o => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hψB o.1
  have hhi' : Integrable (fun o => ψ o.1*h o) (μ.prod (Measure.count : Measure Bool)) := by
    apply hhi.bdd_mul (c := 1) (hψ.comp measurable_fst).aestronglyMeasurable
    exact ae_of_all _ fun o => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hψB o.1
  have hki' : Integrable (fun z => ψ z*k z) μ := by
    apply hkI.bdd_mul (c := 1) hψ.aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hψB z
  have hji' : Integrable (fun z => ψ z*j z) μ := by
    apply hjI.bdd_mul (c := 1) hψ.aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hψB z
  have hG' := signed_covariate_modulation μ g k ψ hgi hkI hG hgi'
  have hH' := signed_covariate_modulation μ h j ψ hhi hjI hH hhi'
  have hMul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ B) : |a*b| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  exact no_shift_rectangle_endpoint μ P Q hQ p _ _ q _ _ hp hq hgm' hgi' hhm' hhi'
    (hψ.mul hkM) hki' (hψ.mul hjM) hji' hG' hH' hg0 hh0 l u r B hl hr hB hpBox
    (hgB.mono fun o ho => hMul _ _ (hψB o.1) ho) (hhB.mono fun o ho => hMul _ _ (hψB o.1) ho) s t hs ht

end Papers.GeneralFunctional.DsFlatFeasibilityComponents
