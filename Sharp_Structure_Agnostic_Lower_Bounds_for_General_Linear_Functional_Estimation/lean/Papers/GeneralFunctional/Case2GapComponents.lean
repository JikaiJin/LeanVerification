module
public import Papers.GeneralFunctional.Case1RiskComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace Papers.GeneralFunctional.Case2GapComponents

/-- Assume [nonnegativity of `b`](hyp:hb); [nonvanishing `I ≠ 0`](hyp:hI); [the quantified membership requirements `∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t`](hyp:hf); [the quantified membership requirements `∀ t ∈ Set.Icc 0 b, HasDerivAt f' (f'' t) t`](hyp:hf'); [the equality `f' 0 = 0`](hyp:hzero); [the quantified bounds `∀ t ∈ Set.Icc 0 b, |f'' t - I| ≤ |I| / 2`](hyp:hcurv). Then [The signed function increment is at least one quarter of the absolute curvature times the squared step](goal).

In notation: `|I| * b ^ 2 / 4 ≤ I.sign * (f b - f 0)`. -/
lemma signed_quadratic_lower (f f' f'' : ℝ → ℝ) (b I : ℝ)
    (hb : 0 ≤ b) (hI : I ≠ 0)
    (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 0 b, HasDerivAt f' (f'' t) t)
    (hzero : f' 0 = 0)
    (hcurv : ∀ t ∈ Icc 0 b, |f'' t-I| ≤ |I|/2) :
    |I| *b^2/4 ≤ Real.sign I*(f b-f 0) := by
  have hsign (t : ℝ) (ht : t ∈ Icc 0 b) : |I|/2 ≤ Real.sign I*f'' t := by
    have hh := hcurv t ht
    rcases lt_or_gt_of_ne hI with hneg | hpos
    · rw [Real.sign_of_neg hneg,abs_of_neg hneg] at *
      nlinarith [(abs_le.mp hh).2]
    · rw [Real.sign_of_pos hpos,abs_of_pos hpos] at *
      nlinarith [(abs_le.mp hh).1]
  have hfirst (t : ℝ) (ht : t ∈ Icc 0 b) : |I| *t/2 ≤ Real.sign I*f' t := by
    have hh := Case1GapComponents.interval_derivative_lower
      (fun u => Real.sign I*f' u) (fun u => Real.sign I*f'' u) t (|I|/2) ht.1
      (fun u hu => (hf' u ⟨hu.1,hu.2.trans ht.2⟩).const_mul _)
      (fun u hu => hsign u ⟨hu.1,hu.2.trans ht.2⟩)
    rw [hzero,mul_zero,sub_zero] at hh
    nlinarith
  have hh := Case1GapComponents.interval_derivative_lower
    (fun t => Real.sign I*(f t-f 0)-(|I|/4)*t^2)
    (fun t => Real.sign I*f' t-(|I|/4)*(2*t)) b 0 hb
    (fun t ht => by
      have hpoly : HasDerivAt (fun x : ℝ => (|I|/4)*x^2) ((|I|/4)*(2*t)) t := by
        simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using
          (hasDerivAt_pow 2 t).const_mul (|I|/4)
      exact (((hf t ht).sub_const (f 0)).const_mul (Real.sign I)).sub hpoly)
    (fun t ht => by nlinarith [hfirst t ht])
  simp only [zero_mul,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero] at hh
  linarith

end Papers.GeneralFunctional.Case2GapComponents

namespace Papers.GeneralFunctional.Case2GapComponents
open Case1GapComponents
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he), and [the quantitative bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hnd), and [the quantitative bound `eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hne), and [the quantitative bound `rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1`](hyp:hNormd), and [the quantitative bound `rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1`](hyp:hNorme), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `b ≤ a₀`](hyp:hb), and [the quantitative bound `4*a₀ ≤ r`](hyp:hr), and [the quantitative bound `4*a₀ ≤ ct`](hyp:hct), and [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect), and [nonnegativity `0 ≤ L₃`](hyp:hL₃), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p q normG normK χ r`)](hyp:hT), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃`)](hyp:hH). Then [Throughout the closed axis segment from zero to b, the actual scalar target path has the displayed first derivative and genuine second derivative, and its diagonal target Hessian differs from the base Hessian by at most L₃ times the path time](goal).

The conclusion in notation is `have g := fun t => χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t); have hess := fun t => targetSecondRaw μ₁ μ₂ μW (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t) χ e e; ∀ t ∈ Set.Icc 0 b, HasDerivAt g (targetFirstRaw μ₁ μ₂ μW (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t) χ e) t ∧ HasDerivAt (deriv g) (hess t) t ∧ |hess t - targetSecondRaw μ₁ μ₂ μW P Q χ e e| ≤ L₃ * t`. -/
lemma actual_axis_derivative_data {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hnd : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hne : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1)
    (hNormd : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1)
    (hNorme : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1)
    (r ct a₀ b : ℝ) (ha₀ : 0 < a₀) (hb : b ≤ a₀) (hr : 4*a₀ ≤ r) (hct : 4*a₀ ≤ ct)
    (hrect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (L₂ L₃ : ℝ) (hL₃ : 0 ≤ L₃)
    (hT : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p q normG normK χ r)
    (hH : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃) :
    let g := fun t => χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t)
    let hess := fun t => targetSecondRaw μ₁ μ₂ μW
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t) χ e e
    ∀ t ∈ Icc 0 b, HasDerivAt g
      (targetFirstRaw μ₁ μ₂ μW
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t) χ e) t ∧
      HasDerivAt (deriv g) (hess t) t ∧
      |hess t-targetSecondRaw μ₁ μ₂ μW P Q χ e e| ≤ L₃*t := by
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1
  let H := (μ₁.prod μ₂).withDensityᵥ e.2
  let g := fun t => χ (signedPathLaw P G t) (signedPathLaw Q H t)
  let hess := fun t => targetSecondRaw μ₁ μ₂ μW (signedPathLaw P G t) (signedPathLaw Q H t) χ e e
  have hct₀ : 0 ≤ ct := by linarith
  have hP (t : ℝ) (ht : |t| ≤ ct) : ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (R : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+t • G := by
    obtain ⟨R,S,hR,_hS,_hAd⟩ := hrect 0 t (by simpa using hct₀) ht
    exact ⟨R,by simpa only [zero_smul,add_zero] using hR⟩
  have hQ (t : ℝ) (ht : |t| ≤ ct) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+t • H := by
    obtain ⟨R,S,_hR,hS,_hAd⟩ := hrect 0 t (by simpa using hct₀) ht
    exact ⟨S,by simpa only [zero_smul,add_zero] using hS⟩
  have hFirst (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt g
      (targetFirstRaw μ₁ μ₂ μW (signedPathLaw P G t) (signedPathLaw Q H t) χ e) t := by
    have htAbs : |t| ≤ a₀ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hb
    have hp := Case1GapComponents.actual_target_partial_derivatives μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne
      r ct a₀ 0 t ha₀ (by simpa using ha₀.le) htAbs hr hct hrect χ hT
    simpa only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] using hp.1
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model P Q p q d e ct hrect
  dsimp only
  intro t ht
  have htAbs : |t| ≤ a₀ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hb
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne
    r ct a₀ 0 t ha₀ (by simpa using ha₀.le) htAbs hr hct hrect
  have hAnchor := actual_shifted_domains μ₁ μ₂ μW M model P Q p q normG normK d e hd he hnd hne
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr hct hrect
  have hp (v : ℝ) : Definitions.twoParameterDensity p d.1 e.1 0 v=Definitions.affineDensity p e.1 v := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  have hq (v : ℝ) : Definitions.twoParameterDensity q d.2 e.2 0 v=Definitions.affineDensity q e.2 v := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  rw [hp,hq] at hDom
  have hp0 : Definitions.twoParameterDensity p d.1 e.1 0 0=p := by funext x; simp [Definitions.twoParameterDensity]
  have hq0 : Definitions.twoParameterDensity q d.2 e.2 0 0=q := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp0,hq0] at hAnchor
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom hAnchor
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model (signedPathLaw P G t) (signedPathLaw Q H t)
    p (Definitions.affineDensity p e.1 t) q (Definitions.affineDensity q e.2 t) e r δ hδ hSeg
  obtain ⟨δ₀,hδ₀,hSeg₀⟩ := hAnchor.2.2.1.2
  have hDiag₀ := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model P Q p p q q e r δ₀ hδ₀ hSeg₀
  have hSecond := (hT _ _ _ _ hDom.1).2 e hDom.2.2.1 e hDom.2.2.1 hDiag
  have hSecondGlobal := diagonal_scalar_second_derivative P Q G H χ a₀ ct t (hess t) ha₀ htAbs (by linarith) hP hQ hSecond
  obtain ⟨_hBase,R,S,_hR,_hS,_hBaseM,hStep,_hStepEnd⟩ :=
    Case1FeasibilityComponents.two_coordinate_domains μ₁ μ₂ μW normG normK M model P Q p q
      e d he hd hne hnd hNorme hNormd r ct a₀ t 0 ha₀ ht.1 (by norm_num) (ht.2.trans hb) ha₀.le hr hct hSwap
  have hChange := (hH P Q p q hAnchor.1).2 e e e (2*a₀) t hStep hAnchor.2.2.1 hAnchor.2.2.1 hDiag₀ hDiag
  refine ⟨hFirst t ht,hSecondGlobal,hChange.trans ?_⟩
  rw [abs_of_nonneg ht.1]
  have ht₀ : 0 ≤ t := ht.1
  have hnorm₀ : 0 ≤ rawDirectionNorm μ₁ μ₂ μW normG normK e := ENNReal.toReal_nonneg
  calc
    _ ≤ L₃*t*1*1*1 := by gcongr
    _ = _ := by ring

end Papers.GeneralFunctional.Case2GapComponents

namespace Papers.GeneralFunctional.Case2GapComponents
open Case1FeasibilityComponents Case1GapComponents

/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [both signed measures induced by the raw direction have zero total mass (`RawCentered μ₁ μ₂ μW (modulateRaw ψ d)`) implies both signed measures induced by the raw direction have zero total mass (`RawCentered μ₁ μ₂ μW (modulateRaw ψ e)`) implies each allowed pair of times has probability laws realizing the signed affine sums with admissible literal densities (`PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d) (modulateRaw ψ e) ct ct`)](hyp:hrect); [both signed measures induced by the raw direction have zero total mass (`RawCentered μ₁ μ₂ μW (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d))`)](hyp:hd); [both signed measures induced by the raw direction have zero total mass (`RawCentered μ₁ μ₂ μW (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK e))`)](hyp:he). Then [The two normalized directions after common modulation admit a presented rectangle with cap `ct` in both coordinates](goal). -/
lemma normalized_modulated_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (ct : ℝ)
    (hrect : RawCentered μ₁ μ₂ μW (modulateRaw ψ d) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ e) →
      PresentedRectangle μ₁ μ₂ μW M model P Q p q (modulateRaw ψ d) (modulateRaw ψ e) ct ct)
    (hd : RawCentered μ₁ μ₂ μW
      (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)))
    (he : RawCentered μ₁ μ₂ μW
      (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK e))) :
    PresentedRectangle μ₁ μ₂ μW M model P Q p q
      (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d))
      (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK e)) ct ct := by
  have hcd := normalization_factor μ₁ μ₂ μW normG normK d
  have hce := normalization_factor μ₁ μ₂ μW normG normK e
  simp only [normalizedRawDirection,modulate_scale] at hd he ⊢
  apply presented_rectangle_scale μ₁ μ₂ μW M model P Q p q _ _ ct _ _
    (by rw [abs_of_pos hcd.1]; exact hcd.2)
    (by rw [abs_of_pos hce.1]; exact hce.2)
  apply hrect
  · exact (centered_scale_iff μ₁ μ₂ μW _ _ (ne_of_gt hcd.1)).mp hd
  · exact (centered_scale_iff μ₁ μ₂ μW _ _ (ne_of_gt hce.1)).mp he

end Papers.GeneralFunctional.Case2GapComponents
