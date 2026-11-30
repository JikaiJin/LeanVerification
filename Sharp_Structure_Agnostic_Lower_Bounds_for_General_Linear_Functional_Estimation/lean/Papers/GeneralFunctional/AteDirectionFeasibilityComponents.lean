module
public import Papers.GeneralFunctional.AteRawDirectionComponents
public import Papers.GeneralFunctional.AteTargetHessianComponents
public import Papers.GeneralFunctional.EqdFeasibilityComponents
public import Papers.GeneralFunctional.Helpers.NoShiftCoupling
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteDirectionFeasibilityComponents

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ P p`)](hyp:hp); [measurability (`Measurable g`)](hyp:hgm); [absolute integrability (`Integrable g μ`)](hyp:hgi); [measurability (`Measurable h`)](hyp:hhm); [absolute integrability (`Integrable h μ`)](hyp:hhi); [the equality `(μ.withDensityᵥ g) Set.univ = 0`](hyp:hg0); [the equality `(μ.withDensityᵥ h) Set.univ = 0`](hyp:hh0); [the almost-everywhere bounds `∀ᵐ (o : E) ∂μ, 0 ≤ p o + s * g o + t * h o`](hyp:hNN). Then [Constructs actual normalized probability endpoints and their exact signed identities from centered integrable density pairs and nonnegative literal densities](goal).

In notation: `∃ R, (↑R).toSignedMeasure = (↑P).toSignedMeasure + s • μ.withDensityᵥ g + t • μ.withDensityᵥ h ∧ RepresentsDensity μ R (Definitions.twoParameterDensity p g h s t)`. -/
lemma two_parameter_probability {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P : ProbabilityMeasure E) (p g h : E → ℝ) (hp : RepresentsDensity μ P p)
    (hgm : Measurable g) (hgi : Integrable g μ) (hhm : Measurable h) (hhi : Integrable h μ)
    (hg0 : (μ.withDensityᵥ g) Set.univ=0) (hh0 : (μ.withDensityᵥ h) Set.univ=0)
    (s t : ℝ) (hNN : ∀ᵐ o ∂μ, 0 ≤ p o+s*g o+t*h o) :
    ∃ R : ProbabilityMeasure E,
      (R : Measure E).toSignedMeasure=(P : Measure E).toSignedMeasure+s • μ.withDensityᵥ g+t • μ.withDensityᵥ h ∧
      RepresentsDensity μ R (Definitions.twoParameterDensity p g h s t) := by
  have hgI0 := hg0
  have hhI0 := hh0
  rw [withDensityᵥ_apply hgi MeasurableSet.univ,Measure.restrict_univ] at hgI0
  rw [withDensityᵥ_apply hhi MeasurableSet.univ,Measure.restrict_univ] at hhI0
  let v := fun o => s*g o+t*h o
  have hvm : Measurable v := (hgm.const_mul s).add (hhm.const_mul t)
  have hvi : Integrable v μ := (hgi.const_mul s).add (hhi.const_mul t)
  have hv0 : (∫ o, v o ∂μ)=0 := by
    change (∫ o, s*g o+t*h o ∂μ)=0
    rw [integral_add (hgi.const_mul s) (hhi.const_mul t),integral_const_mul,integral_const_mul,hgI0,hhI0]
    ring
  have hNonneg : ∀ᵐ o ∂μ, 0 ≤ p o+1*v o := by
    filter_upwards [hNN] with o ho
    simpa only [v,one_mul,add_assoc] using ho
  obtain ⟨R,hR,hRep⟩ := EqdFeasibilityComponents.affine_probability μ P p v hp hvm hvi hv0 1 hNonneg
  have hvDensity : μ.withDensityᵥ v=s • μ.withDensityᵥ g+t • μ.withDensityᵥ h := by
    change μ.withDensityᵥ ((fun o => s*g o)+(fun o => t*h o))=_
    rw [withDensityᵥ_add (hgi.const_mul s) (hhi.const_mul t),
      Case1FeasibilityComponents.density_scale,Case1FeasibilityComponents.density_scale]
  have hFn : (fun o => p o+1*v o)=Definitions.twoParameterDensity p g h s t := by
    funext o
    dsimp only [v,Definitions.twoParameterDensity]
    ring
  rw [hFn] at hRep
  rw [one_smul,hvDensity] at hR
  exact ⟨R,by simpa only [add_assoc] using hR,hRep⟩

/-- Assume [`Q` equals `trainingMarginal P`](hyp:hQ); [`G.map Prod.fst` equals `K`](hyp:hG); [`H.map Prod.fst` equals `L`](hyp:hH); [`(R : Measure (Z × W)).toSignedMeasure` equals `(P : Measure (Z × W)).toSignedMeasure+s • G+t • H`](hyp:hR); [`(S : Measure Z).toSignedMeasure` equals `(Q : Measure Z).toSignedMeasure+s • K+t • L`](hyp:hS). Then [Compatible signed directions give the actual no-shift coupling of both realized two-parameter probability endpoints](goal). -/
lemma two_parameter_no_shift_coupling {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hQ : Q=trainingMarginal P)
    (G H : SignedMeasure (Z × W)) (K L : SignedMeasure Z)
    (hG : G.map Prod.fst=K) (hH : H.map Prod.fst=L)
    (s t : ℝ) (R : ProbabilityMeasure (Z × W)) (S : ProbabilityMeasure Z)
    (hR : (R : Measure (Z × W)).toSignedMeasure=(P : Measure (Z × W)).toSignedMeasure+s • G+t • H)
    (hS : (S : Measure Z).toSignedMeasure=(Q : Measure Z).toSignedMeasure+s • K+t • L) :
    S=trainingMarginal R := by
  have hBase : (P : Measure (Z × W)).toSignedMeasure.map Prod.fst=(Q : Measure Z).toSignedMeasure := by
    rw [hQ]
    exact training_marginal_signed_map P
  apply probability_marginal_of_signed_map R S
  rw [hR,hS,VectorMeasure.map_add,VectorMeasure.map_add,VectorMeasure.map_smul,VectorMeasure.map_smul,hBase,hG,hH]

/-- Assume [positivity `0 < ε`](hyp:hε), and [positivity `0 < B`](hyp:hB), and [the quantitative bound `|g| ≤ B`](hyp:hg), and [the quantitative bound `|h| ≤ B`](hyp:hh), and [the quantitative bound `|s| ≤ ε/(4*B)`](hyp:hs), and [the quantitative bound `|t| ≤ ε/(4*B)`](hyp:ht). Then [A common symmetric time cap bounds both signed density steps uniformly, including zero steps and both time signs](goal).

The conclusion in notation is `|s * g + t * h| ≤ ε / 2`. -/
lemma two_parameter_step_bound (ε B g h s t : ℝ) (hε : 0 < ε) (hB : 0 < B)
    (hg : |g| ≤ B) (hh : |h| ≤ B) (hs : |s| ≤ ε/(4*B)) (ht : |t| ≤ ε/(4*B)) :
    |s*g+t*h| ≤ ε/2 := by
  calc
    _ ≤ |s*g|+|t*h| := abs_add_le _ _
    _ = |s| * |g|+|t| * |h| := by rw [abs_mul,abs_mul]
    _ ≤ (ε/(4*B))*B+(ε/(4*B))*B :=
      add_le_add (mul_le_mul hs hg (abs_nonneg _) (by positivity)) (mul_le_mul ht hh (abs_nonneg _) (by positivity))
    _ = _ := by field_simp;ring

/-- With [strict positivity of `l`](hyp:hl); [strict positivity of `r`](hyp:hr); [strict positivity of `B`](hyp:hB); [the bound `l ≤ p` and the bound `p ≤ u`](hyp:hp); [the bound `|g| ≤ B`](hyp:hg); [the bound `|h| ≤ B`](hyp:hh); [the bound `|s| ≤ min (l / 2) r / (4 * B)`](hyp:hs); [the bound `|t| ≤ min (l / 2) r / (4 * B)`](hyp:ht), [A positive anchor margin and a common time cap preserve the original binary density box and uncertainty radius](goal). -/
lemma two_parameter_density_box (l u r B p g h s t : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hp : l ≤ p ∧ p ≤ u) (hg : |g| ≤ B) (hh : |h| ≤ B)
    (hs : |s| ≤ (min (l/2) r)/(4*B)) (ht : |t| ≤ (min (l/2) r)/(4*B)) :
    l/2 ≤ p+s*g+t*h ∧ p+s*g+t*h ≤ 2*u ∧ |p+s*g+t*h-p| ≤ r := by
  have hε : 0 < min (l/2) r := lt_min (half_pos hl) hr
  have hStep := two_parameter_step_bound (min (l/2) r) B g h s t hε hB hg hh hs ht
  have hL := min_le_left (l/2) r
  have hR := min_le_right (l/2) r
  have hEq : p+s*g+t*h-p=s*g+t*h := by ring
  refine ⟨?_,?_,?_⟩
  · linarith [neg_abs_le (s*g+t*h)]
  · linarith [le_abs_self (s*g+t*h)]
  · rw [hEq]
    linarith


/-- Assume [the almost-everywhere bounds `∀ᵐ x ∂μ, |f x-g x| ≤ C`](hyp:h). Then [An almost-everywhere absolute difference bound controls the original reference density distance](goal).

The conclusion in notation is `densityDistance μ f g ≤ ENNReal.ofReal C`. -/
lemma density_distance_le_of_ae_abs_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f g : E → ℝ) (C : ℝ) (h : ∀ᵐ x ∂μ, |f x-g x| ≤ C) :
    densityDistance μ f g ≤ ENNReal.ofReal C := by
  change eLpNorm (fun x => f x-g x) ⊤ μ ≤ ENNReal.ofReal C
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (h.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)

/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`qhat` represents the density of `Qhat` relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hq); [`Qhat` equals `trainingMarginal Phat`](hyp:hQhat); [`l` is positive](hyp:hl); [`r` is positive](hyp:hr); [`B` is positive](hyp:hB); [for almost every `o ∂binaryReference μX`, `l` is at most `phat o` and `phat o` is at most `u`](hyp:hpBox); [for almost every `z ∂μX.prod (Measure.count : Measure Bool)`, `l` is at most `qhat z`](hyp:hqLower); [`d.1` is measurable and `d.1` is integrable under `(binaryReference μX)` and `d.2` is measurable and `d.2` is integrable under `(μX.prod (Measure.count : Measure Bool))`](hyp:hD); [`e.1` is measurable and `e.1` is integrable under `(binaryReference μX)` and `e.2` is measurable and `e.2` is integrable under `(μX.prod (Measure.count : Measure Bool))`](hyp:hE); [`((binaryReference μX).withDensityᵥ d.1).map Prod.fst` equals `(μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2`](hyp:hDproj); [`((binaryReference μX).withDensityᵥ e.1).map Prod.fst` equals `(μX.prod (Measure.count : Measure Bool)).withDensityᵥ e.2`](hyp:hEproj); [for almost every `o ∂binaryReference μX`, `|d.1 o|` is at most `B`](hyp:hDG); [for almost every `o ∂binaryReference μX`, `|e.1 o|` is at most `B`](hyp:hEG); [for almost every `z ∂μX.prod (Measure.count : Measure Bool)`, `|d.2 z|` is at most `B`](hyp:hDK); [for almost every `z ∂μX.prod (Measure.count : Measure Bool)`, `|e.2 z|` is at most `B`](hyp:hEK). Then [Constructs actual original-model rectangles for every bounded measurable centered modulation, with a positive explicit radius cap](goal). -/
lemma bounded_binary_modulation_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Qhat qhat)
    (hQhat : Qhat=trainingMarginal Phat)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ u)
    (hqLower : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ qhat z)
    (d e : RawDirection (X × Bool) Bool)
    (hD : Measurable d.1 ∧ Integrable d.1 (binaryReference μX) ∧
      Measurable d.2 ∧ Integrable d.2 (μX.prod (Measure.count : Measure Bool)))
    (hE : Measurable e.1 ∧ Integrable e.1 (binaryReference μX) ∧
      Measurable e.2 ∧ Integrable e.2 (μX.prod (Measure.count : Measure Bool)))
    (hDproj : ((binaryReference μX).withDensityᵥ d.1).map Prod.fst=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2)
    (hEproj : ((binaryReference μX).withDensityᵥ e.1).map Prod.fst=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ e.2)
    (hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ B)
    (hEG : ∀ᵐ o ∂binaryReference μX, |e.1 o| ≤ B)
    (hDK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |d.2 z| ≤ B)
    (hEK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |e.2 z| ≤ B) :
    ∃ ct : ℝ, 0 < ct ∧ ct ≤ (min (l/2) r)/(4*B) ∧ ∀ ψ : X → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ d) →
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ e) →
      PresentedRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u))
        Phat Qhat phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ct ct ∧
      (∀ s t : ℝ, |s| ≤ ct → |t| ≤ ct →
        densityDistance (binaryReference μX)
          (Definitions.twoParameterDensity phat (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t) phat ≤ ENNReal.ofReal r ∧
        densityDistance (μX.prod (Measure.count : Measure Bool))
          (Definitions.twoParameterDensity qhat (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t) qhat ≤ ENNReal.ofReal r) := by
  let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure Bool)
  let ε := min (l/2) r
  let ct := ε/(4*B)
  have hε : 0 < ε := lt_min (half_pos hl) hr
  have hct : 0 < ct := div_pos hε (by positivity)
  refine ⟨ct,hct,le_rfl,?_⟩
  intro ψ hψ hψBound hDC hEC
  let dg := (modulateRaw ψ d).1
  let eg := (modulateRaw ψ e).1
  let dk := (modulateRaw ψ d).2
  let ek := (modulateRaw ψ e).2
  have hDint := modulated_no_shift_integrable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
    d.1 d.2 hD.2.1 hD.2.2.2 ψ hψ 1 hψBound
  have hEint := modulated_no_shift_integrable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
    e.1 e.2 hE.2.1 hE.2.2.2 ψ hψ 1 hψBound
  have hdgm : Measurable dg := (hψ.comp (measurable_fst.comp measurable_fst)).mul hD.1
  have hegm : Measurable eg := (hψ.comp (measurable_fst.comp measurable_fst)).mul hE.1
  have hdkm : Measurable dk := (hψ.comp measurable_fst).mul hD.2.2.1
  have hekm : Measurable ek := (hψ.comp measurable_fst).mul hE.2.2.1
  have hMul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ B) : |a*b| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hdgB : ∀ᵐ o ∂μ, |dg o| ≤ B := hDG.mono fun o ho => hMul _ _ (hψBound o.1.1) ho
  have hegB : ∀ᵐ o ∂μ, |eg o| ≤ B := hEG.mono fun o ho => hMul _ _ (hψBound o.1.1) ho
  have hdkB : ∀ᵐ z ∂ν, |dk z| ≤ B := hDK.mono fun z hz => hMul _ _ (hψBound z.1) hz
  have hekB : ∀ᵐ z ∂ν, |ek z| ≤ B := hEK.mono fun z hz => hMul _ _ (hψBound z.1) hz
  have hPBounds (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
      ∀ᵐ o ∂μ, l/2 ≤ Definitions.twoParameterDensity phat dg eg s t o ∧
        Definitions.twoParameterDensity phat dg eg s t o ≤ 2*u ∧
        |Definitions.twoParameterDensity phat dg eg s t o-phat o| ≤ r := by
    filter_upwards [hpBox,hdgB,hegB] with o ho hd he
    exact two_parameter_density_box l u r B (phat o) (dg o) (eg o) s t hl hr hB ho hd he hs ht
  have hQBounds (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
      ∀ᵐ z ∂ν, 0 ≤ Definitions.twoParameterDensity qhat dk ek s t z ∧
        |Definitions.twoParameterDensity qhat dk ek s t z-qhat z| ≤ r := by
    filter_upwards [hqLower,hdkB,hekB] with z hz hd he
    have hStep := two_parameter_step_bound ε B (dk z) (ek z) s t hε hB hd he hs ht
    have hL : ε ≤ l/2 := min_le_left _ _
    have hR : ε ≤ r := min_le_right _ _
    have hEq : Definitions.twoParameterDensity qhat dk ek s t z-qhat z=s*dk z+t*ek z := by
      dsimp only [Definitions.twoParameterDensity]
      ring
    refine ⟨?_,?_⟩
    · change 0 ≤ qhat z+s*dk z+t*ek z
      linarith [neg_abs_le (s*dk z+t*ek z)]
    · rw [hEq]
      linarith
  have hDistP (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
      densityDistance μ (Definitions.twoParameterDensity phat dg eg s t) phat ≤ ENNReal.ofReal r :=
    density_distance_le_of_ae_abs_bound μ _ _ r ((hPBounds s t hs ht).mono fun _ hx => hx.2.2)
  have hDistQ (s t : ℝ) (hs : |s| ≤ ct) (ht : |t| ≤ ct) :
      densityDistance ν (Definitions.twoParameterDensity qhat dk ek s t) qhat ≤ ENNReal.ofReal r :=
    density_distance_le_of_ae_abs_bound ν _ _ r ((hQBounds s t hs ht).mono fun _ hx => hx.2)
  constructor
  · intro s t hs ht
    obtain ⟨R,hR,hRepR⟩ := two_parameter_probability μ Phat phat dg eg hp hdgm hDint.1 hegm hEint.1
      hDC.1 hEC.1 s t ((hPBounds s t hs ht).mono fun _ hx => (half_pos hl).le.trans hx.1)
    obtain ⟨S,hS,hRepS⟩ := two_parameter_probability ν Qhat qhat dk ek hq hdkm hDint.2 hekm hEint.2
      hDC.2 hEC.2 s t ((hQBounds s t hs ht).mono fun _ hx => hx.1)
    have hDP := modulated_no_shift_marginal μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      d.1 d.2 hD.2.1 hD.2.2.2 hDproj.symm ψ hψ 1 hψBound
    have hEP := modulated_no_shift_marginal μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      e.1 e.2 hE.2.1 hE.2.2.2 hEproj.symm ψ hψ 1 hψBound
    have hCouple := two_parameter_no_shift_coupling Phat Qhat hQhat
      (μ.withDensityᵥ dg) (μ.withDensityᵥ eg) (ν.withDensityᵥ dk) (ν.withDensityᵥ ek) hDP hEP s t R S hR hS
    have hMem : R ∈ binaryLocalLaws μX phat r l u :=
      ⟨Definitions.twoParameterDensity phat dg eg s t,hRepR,True.intro,hDistP s t hs ht,
        (hPBounds s t hs ht).mono fun _ hx => ⟨hx.1,hx.2.1⟩⟩
    refine ⟨R,S,hR,hS,⟨hMem,hCouple⟩,hRepR,hRepS,?_⟩
    have hBox : ∀ᵐ o ∂μ, l/2 ≤ Definitions.twoParameterDensity phat dg eg s t o ∧
        Definitions.twoParameterDensity phat dg eg s t o ≤ 2*u :=
      (hPBounds s t hs ht).mono fun _ hx => ⟨hx.1,hx.2.1⟩
    have hByZ := (Measure.ae_ae_of_ae_prod hBox).mono fun _ hx => Measure.ae_count_iff.mp hx
    have hByX := Measure.ae_ae_of_ae_prod hByZ
    filter_upwards [hByX] with x hx
    refine ⟨?_,Integrable.of_finite,Integrable.of_finite⟩
    intro dy
    exact (Measure.ae_count_iff.mp hx) dy.1 dy.2
  · intro s t hs ht
    exact ⟨hDistP s t hs ht,hDistQ s t hs ht⟩


-- keep: Currently unused saved-checkpoint/API compatibility endpoint bounded_binary_regular_modulation_rectangle in AteDirectionFeasibilityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference μX) Phat phat`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Qhat qhat`)](hyp:hq); [the equality `Qhat = trainingMarginal Phat`](hyp:hQhat); [positivity of `l`](hyp:hl); [positivity of `r`](hyp:hr); [positivity of `B`](hyp:hB); [the almost-everywhere bounds `∀ᵐ (o : (X × Bool) × Bool) ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, l ≤ qhat z`](hyp:hqLower); [measurability (`Measurable d.1 ∧ Integrable d.1 (binaryReference μX) ∧ Measurable d.2 ∧ Integrable d.2 (μX.prod Measure.count)`)](hyp:hD); [measurability (`Measurable e.1 ∧ Integrable e.1 (binaryReference μX) ∧ Measurable e.2 ∧ Integrable e.2 (μX.prod Measure.count)`)](hyp:hE); [the equality `((binaryReference μX).withDensityᵥ d.1).map Prod.fst = (μX.prod Measure.count).withDensityᵥ d.2`](hyp:hDproj); [the equality `((binaryReference μX).withDensityᵥ e.1).map Prod.fst = (μX.prod Measure.count).withDensityᵥ e.2`](hyp:hEproj); [the almost-everywhere bounds `∀ᵐ (o : (X × Bool) × Bool) ∂binaryReference μX, |d.1 o| ≤ B`](hyp:hDG); [the almost-everywhere bounds `∀ᵐ (o : (X × Bool) × Bool) ∂binaryReference μX, |e.1 o| ≤ B`](hyp:hEG); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, |d.2 z| ≤ B`](hyp:hDK); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μX.prod Measure.count, |e.2 z| ≤ B`](hyp:hEK). Then [The same radius and literal density bounds give an original regular rectangle as well as presented model feasibility](goal).

In notation: `∃ ct, 0 < ct ∧ ct ≤ min (l / 2) r / (4 * B) ∧ ∀ (ψ : X → ℝ), Measurable ψ → (∀ (x : X), |ψ x| ≤ 1) → RawCentered μX Measure.count Measure.count (modulateRaw ψ d) → RawCentered μX Measure.count Measure.count (modulateRaw ψ e) → RegularRectangle μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) phat qhat r Phat Qhat phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ∧ PresentedRectangle μX Measure.count Measure.count (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ct ct`. -/
lemma bounded_binary_regular_modulation_rectangle {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Qhat qhat)
    (hQhat : Qhat=trainingMarginal Phat)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ u)
    (hqLower : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ qhat z)
    (d e : RawDirection (X × Bool) Bool)
    (hD : Measurable d.1 ∧ Integrable d.1 (binaryReference μX) ∧
      Measurable d.2 ∧ Integrable d.2 (μX.prod (Measure.count : Measure Bool)))
    (hE : Measurable e.1 ∧ Integrable e.1 (binaryReference μX) ∧
      Measurable e.2 ∧ Integrable e.2 (μX.prod (Measure.count : Measure Bool)))
    (hDproj : ((binaryReference μX).withDensityᵥ d.1).map Prod.fst=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2)
    (hEproj : ((binaryReference μX).withDensityᵥ e.1).map Prod.fst=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ e.2)
    (hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ B)
    (hEG : ∀ᵐ o ∂binaryReference μX, |e.1 o| ≤ B)
    (hDK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |d.2 z| ≤ B)
    (hEK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |e.2 z| ≤ B) :
    ∃ ct : ℝ, 0 < ct ∧ ct ≤ (min (l/2) r)/(4*B) ∧
      ∀ ψ : X → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ d) →
      RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ e) →
      RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u))
        phat qhat r Phat Qhat phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ∧
      PresentedRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) (noShiftLocalModel (binaryLocalLaws μX phat r l u))
        Phat Qhat phat qhat (modulateRaw ψ d) (modulateRaw ψ e) ct ct := by
  obtain ⟨ct,hct,hCap,hData⟩ := bounded_binary_modulation_rectangle μX Phat Qhat phat qhat hp hq hQhat
    l u r B hl hr hB hpBox hqLower d e hD hE hDproj hEproj hDG hEG hDK hEK
  refine ⟨ct,hct,hCap,?_⟩
  intro ψ hψ hBound hDC hEC
  obtain ⟨hPresented,hDistances⟩ := hData ψ hψ hBound hDC hEC
  exact ⟨⟨ct,ct,hct,hct,hPresented,hDistances⟩,hPresented⟩


/-- With [`phat` representing the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`qhat` representing the density of `Qhat` relative to `(μX.prod Measure.count)`](hyp:hq); [the equality `Qhat = trainingMarginal Phat`](hyp:hQhat); [strict positivity of `l`](hyp:hl); [strict positivity of `r`](hyp:hr); [strict positivity of `B`](hyp:hB); [for almost every `o` under `binaryReference μX`, the bound `l ≤ phat o` and the bound `phat o ≤ u`](hyp:hpBox); [for almost every `z` under `μX.prod Measure.count`, the bound `l ≤ qhat z`](hyp:hqLower); [measurability of `d.1` and absolute integrability of `d.1` under `(binaryReference μX)` and measurability of `d.2` and absolute integrability of `d.2` under `(μX.prod Measure.count)`](hyp:hD); [the equality `((binaryReference μX).withDensityᵥ d.1).map Prod.fst = (μX.prod Measure.count).withDensityᵥ d.2`](hyp:hDproj); [for almost every `o` under `binaryReference μX`, the bound `|d.1 o| ≤ B`](hyp:hDG); [for almost every `z` under `μX.prod Measure.count`, the bound `|d.2 z| ≤ B`](hyp:hDK), [A bounded compatible direction has the original centered covariate modulation paths in the full binary model](goal). -/
lemma bounded_binary_modulation_path {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Qhat qhat)
    (hQhat : Qhat=trainingMarginal Phat)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ u)
    (hqLower : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ qhat z)
    (d : RawDirection (X × Bool) Bool)
    (hD : Measurable d.1 ∧ Integrable d.1 (binaryReference μX) ∧
      Measurable d.2 ∧ Integrable d.2 (μX.prod (Measure.count : Measure Bool)))
    (hDproj : ((binaryReference μX).withDensityᵥ d.1).map Prod.fst=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2)
    (hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ B)
    (hDK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |d.2 z| ≤ B) :
    Assumptions.Z1ModulationPath μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat d.1 d.2 := by
  have hZeroData : Measurable (0 : (X × Bool) × Bool → ℝ) ∧
      Integrable (0 : (X × Bool) × Bool → ℝ) (binaryReference μX) ∧
      Measurable (0 : X × Bool → ℝ) ∧ Integrable (0 : X × Bool → ℝ) (μX.prod (Measure.count : Measure Bool)) :=
    ⟨measurable_const,integrable_zero _ _ _,measurable_const,integrable_zero _ _ _⟩
  have hZeroProj : (((binaryReference μX).withDensityᵥ (0 : (X × Bool) × Bool → ℝ)).map Prod.fst)=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ (0 : X × Bool → ℝ) := by simp
  have hZeroG : ∀ᵐ o ∂binaryReference μX, |(0 : (X × Bool) × Bool → ℝ) o| ≤ B := by
    exact ae_of_all _ fun _ => by simpa only [Pi.zero_apply,abs_zero] using hB.le
  have hZeroK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |(0 : X × Bool → ℝ) z| ≤ B := by
    exact ae_of_all _ fun _ => by simpa only [Pi.zero_apply,abs_zero] using hB.le
  obtain ⟨ct,hct,_hCap,hData⟩ := bounded_binary_modulation_rectangle μX Phat Qhat phat qhat hp hq hQhat
    l u r B hl hr hB hpBox hqLower d 0 hD hZeroData hDproj hZeroProj hDG hZeroG hDK hZeroK
  refine ⟨ct,hct,?_⟩
  intro ψ hψ hBound
  dsimp only
  intro hG0 hK0 t ht
  have hDC : RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (modulateRaw ψ d) := ⟨hG0,hK0⟩
  have hEC : RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (modulateRaw ψ (0 : RawDirection (X × Bool) Bool)) := by
    have hz : modulateRaw ψ (0 : RawDirection (X × Bool) Bool)=0 := by
      apply Prod.ext <;> funext z <;> simp [modulateRaw]
    rw [hz]
    change (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ (0 : (X × Bool) × Bool → ℝ)) Set.univ=0 ∧
      ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ (0 : X × Bool → ℝ)) Set.univ=0
    rw [withDensityᵥ_zero,withDensityᵥ_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨R,S,hR,hS,hAd⟩ := (hData ψ hψ hBound hDC hEC).1 t 0 ht (by simpa using hct.le)
  exact ⟨R,S,by simpa only [modulateRaw,zero_smul,add_zero] using hR,
    by simpa only [modulateRaw,zero_smul,add_zero] using hS,hAd.1⟩

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference μX) Phat phat`)](hyp:hp); [positivity of `l`](hyp:hl); [membership `(P, Q) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u)`](hyp:hPQ); [membership `(R, S) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u)`](hyp:hRS). Then [Two candidates of the original binary model have finite distance between their original selected target density versions](goal).

In notation: `densityDistance (μX.prod Measure.count) (applicationDensity (μX.prod Measure.count) (fun x => True) Q) (applicationDensity (μX.prod Measure.count) (fun x => True) S) < ⊤`. -/
lemma binary_selected_target_distance_lt_top {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (r l u : ℝ) (hl : 0 < l)
    (P R : ProbabilityMeasure ((X × Bool) × Bool)) (Q S : ProbabilityMeasure (X × Bool))
    (hPQ : (P,Q) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u))
    (hRS : (R,S) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u)) :
    densityDistance (μX.prod (Measure.count : Measure Bool))
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) Q)
      (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True) S) < ⊤ := by
  let ν := μX.prod (Measure.count : Measure Bool)
  let q := applicationDensity ν (fun _ => True)
  have hAdP := AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u P Q hPQ
  have hAdR := AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u R S hRS
  have hBX := AteTargetRegularityComponents.binary_base_slice_bounds μX l u hl _ P Q _ _ hAdP hPQ.2
  have hBY := AteTargetRegularityComponents.binary_base_slice_bounds μX l u hl _ R S _ _ hAdR hRS.2
  have hBP := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hBX
  have hBR := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hBY
  have hDiff : ∀ᵐ z ∂ν, |q Q z-q S z| ≤ 8*|u| := by
    filter_upwards [hBP,hBR] with z hzP hzR
    have hQ : l ≤ q Q z ∧ q Q z ≤ 4*|u| := hzP.2 z.2
    have hS : l ≤ q S z ∧ q S z ≤ 4*|u| := hzR.2 z.2
    calc
      _ ≤ |q Q z|+|q S z| := abs_sub _ _
      _ = q Q z+q S z := by rw [abs_of_nonneg (hl.le.trans hQ.1),abs_of_nonneg (hl.le.trans hS.1)]
      _ ≤ _ := by linarith [hQ.2,hS.2]
  exact (density_distance_le_of_ae_abs_bound ν _ _ (8*|u|) hDiff).trans_lt ENNReal.ofReal_lt_top

/-- With [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [`(Phat,Qhat)` belongs to `noShiftLocalModel (binaryLocalLaws μX phat r l u)`](hyp:hAnchor); [both signed measures induced by the raw direction have zero total mass (`RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d`)](hyp:hCentered); [one positive radius working for every measurable first-coordinate multiplier bounded by one whose two modulated signed densities are centered, with actual probability-law realizations in the model for both signed affine paths throughout that radius](hyp:hMod), [The centered modulation path supplies a jointly feasible two-sided probability-law path for the original binary density selectors, with finite density distances from the anchor and membership in the same original local no-shift model](goal).

Centered modulation closure yields the original joint local path with original law selectors and finite density distances. -/
lemma binary_joint_path_of_modulation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (r l u : ℝ) (hl : 0 < l)
    (hAnchor : (Phat,Qhat) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u))
    (d : RawDirection (X × Bool) Bool)
    (hCentered : RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d)
    (hMod : Assumptions.Z1ModulationPath μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat d.1 d.2) :
    Assumptions.JointDirectionLocalPath (binaryReference μX) (μX.prod (Measure.count : Measure Bool))
      (binaryPresentation μX Phat phat) (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True))
      (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat
      ((binaryReference μX).withDensityᵥ d.1) ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2) := by
  classical
  have hAnchorP : binaryPresentation μX Phat phat Phat=phat := by simp [binaryPresentation,anchoredApplicationDensity]
  obtain ⟨ct,hct,hData⟩ := hMod
  refine ⟨ct,hct,?_⟩
  intro t ht
  have hOne : ∀ x : X, |(1 : ℝ)| ≤ 1 := by intro x;norm_num
  have hG0 : (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ
      (fun o => (1 : ℝ)*d.1 o)) Set.univ=0 := by simpa only [one_mul] using hCentered.1
  have hK0 : ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ
      (fun z => (1 : ℝ)*d.2 z)) Set.univ=0 := by simpa only [one_mul] using hCentered.2
  obtain ⟨R,S,hR,hS,hMem⟩ := hData (fun _ => 1) measurable_const hOne hG0 hK0 t ht
  have hPresent := AteApplicationComponents.binary_candidate_presentation μX Phat phat hp r l u R hMem.1
  have hDistP : densityDistance (binaryReference μX) (binaryPresentation μX Phat phat R)
      (binaryPresentation μX Phat phat Phat) < ⊤ := by
    rw [hAnchorP]
    exact hPresent.2.1.trans_lt ENNReal.ofReal_lt_top
  have hDistQ := binary_selected_target_distance_lt_top μX Phat phat hp r l u hl R Phat S Qhat hMem hAnchor
  exact ⟨R,S,by simpa only [one_mul,binaryReference] using hR,by simpa only [one_mul] using hS,hMem,hDistP,hDistQ⟩


/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Qhat qhat`](hyp:hq), and [the identity `Qhat=trainingMarginal Phat`](hyp:hQhat), and [positivity `0 < l`](hyp:hl), and [positivity `0 < r`](hyp:hr), and [positivity `0 < B`](hyp:hB), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ u`](hyp:hpBox), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ qhat z`](hyp:hqLower), and [membership or inclusion `(Phat,Qhat) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u)`](hyp:hAnchor), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))) (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))) d`)](hyp:hFinite), and [zero integral of both raw direction densities (`RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d`)](hyp:hCentered), and [the identity `((binaryReference μX).withDensityᵥ d.1).map Prod.fst= (μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2`](hyp:hProj), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ B`](hyp:hDG), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |d.2 z| ≤ B`](hyp:hDK). Then [Finite actual gauge directions with the stated anchor margins yield the original joint perturbation and bounded modulation closure](goal).

The conclusion in notation is `Definitions.JointPerturbation (binaryReference μX) (μX.prod Measure.count) (binaryPresentation μX Phat phat) (applicationDensity (μX.prod Measure.count) fun x => True) (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat ((binaryReference μX).withDensityᵥ d.1) ((μX.prod Measure.count).withDensityᵥ d.2) ∧ Assumptions.Z1ModulationPath μX Measure.count Measure.count (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat d.1 d.2`. -/
lemma bounded_binary_joint_perturbation_and_modulation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Qhat qhat)
    (hQhat : Qhat=trainingMarginal Phat)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ u)
    (hqLower : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ qhat z)
    (hAnchor : (Phat,Qhat) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u))
    (d : RawDirection (X × Bool) Bool)
    (hFinite : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool))
      (ReferenceDirectionNormComponents.referenceDensityGauge ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod (Measure.count : Measure Bool))) d)
    (hCentered : RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d)
    (hProj : ((binaryReference μX).withDensityᵥ d.1).map Prod.fst=
      (μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2)
    (hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ B)
    (hDK : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), |d.2 z| ≤ B) :
    Definitions.JointPerturbation (binaryReference μX) (μX.prod (Measure.count : Measure Bool))
      (binaryPresentation μX Phat phat) (applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True))
      (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat
      ((binaryReference μX).withDensityᵥ d.1) ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ d.2) ∧
    Assumptions.Z1ModulationPath μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (noShiftLocalModel (binaryLocalLaws μX phat r l u)) Phat Qhat d.1 d.2 := by
  have hData : Measurable d.1 ∧ Integrable d.1 (binaryReference μX) ∧ Measurable d.2 ∧
      Integrable d.2 (μX.prod (Measure.count : Measure Bool)) :=
    ⟨hFinite.1,hFinite.2.1,hFinite.2.2.1,hFinite.2.2.2.1⟩
  have hMod := bounded_binary_modulation_path μX Phat Qhat phat qhat hp hq hQhat l u r B hl hr hB hpBox hqLower
    d hData hProj hDG hDK
  have hDensity := AteRawDirectionComponents.finite_gauge_direction_mass_density
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
    (μX.prod (Measure.count : Measure Bool)) d hFinite hCentered.1 hCentered.2
  have hPath := binary_joint_path_of_modulation μX Phat Qhat phat hp r l u hl hAnchor d hCentered hMod
  exact ⟨⟨hDensity,hPath⟩,hMod⟩

end Papers.GeneralFunctional.AteDirectionFeasibilityComponents
