module
public import Papers.GeneralFunctional.Case2GapComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace Papers.GeneralFunctional.Case2RiskComponents
variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
omit [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W] in
/-- With [the bound `|c| ≤ 1`](hyp:hc); [for every `(x : Z₁)`, the bound `|ψ x| ≤ 1`](hyp:hψ); [the bound `|a| ≤ ct`](hyp:ha); [for every `(t : ℝ)`, whenever the bound `|t| ≤ ct`, for every `(z : Z₁ × Z₂)`, the equality `rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = rawAlpha valueα p q z`](hyp:hInv), [The exact identity `rawAlpha valueα (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a) (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) z = rawAlpha valueα p q z` holds](goal). -/
lemma scaled_bump_alpha_invariant
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (c a ct : ℝ)
    (hc : |c| ≤ 1) (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct → ∀ z,
      rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = rawAlpha valueα p q z) :
    ∀ z, rawAlpha valueα
      (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) z = rawAlpha valueα p q z := by
  intro z
  have ht : |a*ψ z.1*c| ≤ ct := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |a| *1*1 := by gcongr; exact hψ z.1
      _ ≤ ct := by simpa only [mul_one] using ha
  have hp : rawAlpha valueα (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) z =
      rawAlpha valueα (Definitions.affineDensity p d.1 (a*ψ z.1*c))
        (Definitions.affineDensity q d.2 (a*ψ z.1*c)) z := by
    apply congrArg₂ (fun (f : Z₂ × W → ℝ) (g : Z₂ → ℝ) => valueα z.1 f g z.2)
    · funext zw
      dsimp only [Definitions.affineDensity,modulateRaw,scaleRaw]
      ring
    · funext z₂
      dsimp only [Definitions.affineDensity,modulateRaw,scaleRaw]
      ring
  exact hp.trans (hInv _ ht z)
/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [the quantified bounds `∀ (x : Z₁), |ψ x| ≤ 1`](hyp:hψ); [the numerical bounds `|a| ≤ ct`](hyp:ha); [the quantified bounds `∀ (t : ℝ), |t| ≤ ct → ∀ (z : Z₁ × Z₂), rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = rawAlpha valueα p q z`](hyp:hInv). Then [The normalized modulated density path preserves the raw auxiliary at the indicated point](goal).

In notation: `rawAlpha valueα (Definitions.affineDensity p (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).1 a) (Definitions.affineDensity q (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).2 a) z = rawAlpha valueα p q z`. -/
lemma normalized_bump_alpha_invariant
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (a ct : ℝ)
    (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct → ∀ z,
      rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z = rawAlpha valueα p q z) :
    ∀ z, rawAlpha valueα
      (Definitions.affineDensity p (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).2 a) z = rawAlpha valueα p q z := by
  have hc := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d
  exact scaled_bump_alpha_invariant p q valueα d ψ _ a ct (by simpa only [abs_of_pos hc.1] using hc.2) hψ ha hInv


end Papers.GeneralFunctional.Case2RiskComponents

namespace Papers.GeneralFunctional.Case2RiskComponents

/-- Assume [the identity `|σ|=1`](hyp:hσ). Then [Multiplying both estimator and target by a scalar of absolute value one preserves the absolute-error quantile](goal).

The conclusion in notation is `absoluteErrorQuantile R (fun x => σ * f x) (σ * target) ξ = absoluteErrorQuantile R f target ξ`. -/
lemma absolute_error_quantile_unit_mul {Ω : Type*} [MeasurableSpace Ω]
    (R : Measure Ω) (f : Ω → ℝ) (target ξ σ : ℝ) (hσ : |σ|=1) :
    absoluteErrorQuantile R (fun x => σ*f x) (σ*target) ξ =
      absoluteErrorQuantile R f target ξ := by
  unfold absoluteErrorQuantile
  congr 1
  funext t
  congr 1
  ext x
  change (|σ*f x-σ*target| ≤ t) ↔ (|f x-target| ≤ t)
  rw [← mul_sub,abs_mul,hσ,one_mul]

/-- Assume [`N` is positive](hyp:hN); [`ξ` is positive and `ξ` is strictly less than `1`](hyp:hξ); [`|σ|` equals `1`](hyp:hσ). Then [Multiplying the target by the specified unit real scalar does not increase the minimax quantile risk](goal). -/
lemma cs_minimax_unit_mul_le {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (σ : ℝ) (hσ : |σ|=1) :
    Definitions.CsMinimaxRisk (fun P Q => σ*χ P Q) N hN ξ hξ classOfLaws ≤
      Definitions.CsMinimaxRisk χ N hN ξ hξ classOfLaws := by
  unfold Definitions.CsMinimaxRisk Causalean.Stat.minimaxValueENNRealOfReal
    Causalean.Stat.minimaxValueENNReal Causalean.Stat.worstCaseRiskENNReal
  refine le_iInf fun f => ?_
  let g : {f : JointSample Z W N → ℝ // Measurable f} :=
    ⟨fun x => σ*f.val x,measurable_const.mul f.property⟩
  apply (iInf_le _ g).trans
  apply iSup_le
  intro PQ
  have hh := absolute_error_quantile_unit_mul (jointSampleLaw PQ.val.1 PQ.val.2 N)
    f.val (χ PQ.val.1 PQ.val.2) ξ σ hσ
  change ENNReal.ofReal (absoluteErrorQuantile _ (fun x => σ*f.val x) _ _) ≤ _
  rw [hh]
  exact le_iSup (fun PQ : classOfLaws => ENNReal.ofReal
    (absoluteErrorQuantile (jointSampleLaw PQ.val.1 PQ.val.2 N) f.val (χ PQ.val.1 PQ.val.2) ξ)) PQ

end Papers.GeneralFunctional.Case2RiskComponents

namespace Papers.GeneralFunctional.Case2RiskComponents
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e`)](hyp:he), and [the quantitative bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hnd), and [the quantitative bound `eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ 1 ∧ eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ 1`](hyp:hne), and [the quantitative bound `rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ 1`](hyp:hNormd), and [the quantitative bound `rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ 1`](hyp:hNorme), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `b ≤ a₀`](hyp:hb), and [the quantitative bound `4*a₀ ≤ r`](hyp:hr), and [the quantitative bound `4*a₀ ≤ ct`](hyp:hct), and [probability-law realizations of the exact two-parameter signed sums with admissible literal raw density presentations throughout the closed rectangle (`PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct`)](hyp:hrect), and [nonnegativity `0 ≤ L₃`](hyp:hL₃), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p q normG normK χ r`)](hyp:hT), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃`)](hyp:hH), and [nonvanishing or inequality `I ≠ 0`](hyp:hI), and [nonnegativity `0 ≤ b`](hyp:hb₀), and [the identity `targetFirstRaw μ₁ μ₂ μW P Q χ e=0`](hyp:hFirst), and [the identity `targetSecondRaw μ₁ μ₂ μW P Q χ e e=I`](hyp:hSecond), and [the quantitative bound `L₃*a₀ ≤ |I|/2`](hyp:hSmall). Then [The sign-oriented target gap along the displayed direction is at least |I|b²/4](goal).

The conclusion in notation is `|I| * b ^ 2 / 4 ≤ I.sign * (χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) b) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) b) - χ P Q)`. -/
lemma quadratic_gap_on_rectangle {Z₁ Z₂ W : Type*}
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
    (hH : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p q normG normK χ r ct L₂ L₃)
    (I : ℝ) (hI : I ≠ 0) (hb₀ : 0 ≤ b)
    (hFirst : targetFirstRaw μ₁ μ₂ μW P Q χ e=0)
    (hSecond : targetSecondRaw μ₁ μ₂ μW P Q χ e e=I)
    (hSmall : L₃*a₀ ≤ |I|/2) :
    |I| *b^2/4 ≤ Real.sign I*(χ
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) b)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) b)-χ P Q) := by
  let f := fun s => χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s)
    (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) s)
  let H := fun s => targetSecondRaw μ₁ μ₂ μW
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s)
    (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) s) χ e e
  have hData := Case2GapComponents.actual_axis_derivative_data μ₁ μ₂ μW M model P Q p q normG normK d e
    hd he hnd hne hNormd hNorme r ct a₀ b ha₀ hb hr hct hrect χ L₂ L₃ hL₃ hT hH
  have hz : deriv f 0=0 := by
    have hh := (hData 0 ⟨le_rfl,hb₀⟩).1.deriv
    simpa only [Case1GapComponents.signedPathLaw_time_zero,hFirst] using hh
  have hLower := Case2GapComponents.signed_quadratic_lower f (deriv f) H b I hb₀ hI
    (fun s hs => (hData s hs).1.differentiableAt.hasDerivAt)
    (fun s hs => (hData s hs).2.1) hz
    (fun s hs => by
      have hh := (hData s hs).2.2
      rw [hSecond] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hs.2.trans hb) hL₃).trans hSmall))
  simpa only [f,Case1GapComponents.signedPathLaw_time_zero] using hLower

end Papers.GeneralFunctional.Case2RiskComponents

namespace Papers.GeneralFunctional.Case2RiskComponents
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [nonnegativity `0 ≤ L₁`](hyp:hL₁), and [nonnegativity `0 ≤ L₂`](hyp:hL₂), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw`)](hyp:hBase), and [a finite locally feasible direction, a regular segment containing the given time, and the path-size cap on absolute time times direction size (`Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r ct P Q pRaw qRaw d b t`)](hyp:hDom), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r valueγ valueα L₁ L₂`)](hyp:hBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r ct valueγ valueα L₂`)](hyp:hTaylor), and [the quantitative bound `(signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W))`](hyp:hTrain), and [the quantified identities and implications `∀ z, rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z=rawAlpha valueα pRaw qRaw z`](hyp:hAlphaInv), and [the scalar inputs `εγ, εα`](hyp:εγ,εα), and [the quantitative bound `2*(L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+ L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ)`](hyp:hBudget). Then [The specified signed-law endpoint belongs to the fitted uncertainty class with the stated regression and auxiliary radii, using the base selected nuisances as the centers](goal).

The conclusion in notation is `(signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t, signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈ fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V)) (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα`. -/
lemma alpha_invariant_fitted_membership {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r ct valueγ valueα L₂)
    (hTrain : (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t : Measure ((Z₁ × Z₂) × W)) ≤
      (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W)))
    (hAlphaInv : ∀ z, rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
      (Definitions.affineDensity qRaw d.2 t) z=rawAlpha valueα pRaw qRaw z)
    (εγ εα : ℝ≥0)
    (hBudget : 2*(L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+
      L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ)) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈
      fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling)
        (fun U => Definitions.selectedGamma valueγ (p U))
        (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
        (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  have hAt := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    (p P) pRaw (q Q) qRaw d r b t hDom.2.1 hDom.2.2.1
  have hErr := ParametricPathComponents.actual_nuisance_step_error μ₁ μ₂ μW M p q coupling P Q pRaw qRaw normG normK
    γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ b t hL₁ hL₂ d hOwner hBase hDom hBounds hTaylor
  apply ParametricPathComponents.fitted_member_of_transferred_step_errors μ₁ μ₂ μW M p q coupling P _ Q _ pRaw _ qRaw _
    γClass αClass Γγ Γα valueγ valueα hOwner hBase.1 hAt.1 hTrain
    (L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)
    0 εγ εα hErr.1 _ hBudget
  · simpa only [mul_zero] using (NNReal.coe_nonneg εα)
  · simp only [hAlphaInv,sub_self,ENNReal.ofReal_zero]
    exact le_of_eq eLpNorm_zero'

end Papers.GeneralFunctional.Case2RiskComponents
