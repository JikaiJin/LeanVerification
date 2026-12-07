module

public import Papers.GeneralFunctional.T1

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.AEInvariantComponents

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the measure `μ` on `(Z₁ × Z₂)`](hyp:μ); [the function `p` with input and output type `(Z₁ × Z₂) × W → ℝ`](hyp:p); [the function `q` with input and output type `Z₁ × Z₂ → ℝ`](hyp:q); [the function `valueγ` with input and output type `Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`](hyp:valueγ); [the function `valueα` with input and output type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:valueα); [the pair of raw direction densities `d, e`](hyp:d,e); [the real parameter `ct`](hyp:ct), [For each real time with absolute value at most ct, the raw regression along direction d and raw auxiliary along direction e equal their anchor versions almost everywhere under μ; the exceptional set may depend on time](goal). -/
def AEInvariantDirections (μ : Measure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    rawGamma valueγ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) =ᵐ[μ] rawGamma valueγ p q ∧
    rawAlpha valueα (Definitions.affineDensity p e.1 t)
      (Definitions.affineDensity q e.2 t) =ᵐ[μ] rawAlpha valueα p q

-- keep: Currently unused saved-checkpoint/API compatibility endpoint pointwise_implies_ae in AEInvariantComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [MeasurableSpace W] in
/-- [Pointwise invariance of the raw nuisance directions implies their almost-everywhere invariance](goal).

In notation: `AEInvariantComponents.AEInvariantDirections μ p q valueγ valueα d e ct`. -/
lemma pointwise_implies_ae (μ : Measure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (h : Assumptions.InvariantDirections p q valueγ valueα d e ct) :
    AEInvariantDirections μ p q valueγ valueα d e ct := by
  intro t ht
  exact ⟨ae_of_all _ (h t ht).1, ae_of_all _ (h t ht).2⟩

/-- Assume [the specified function has finite range (`(Set.range ψ).Finite`)](hyp:hfinite); [`|c|` is at most `1`](hyp:hc); [for every `x`, `|ψ x|` is at most `1`](hyp:hψ); [`|a|` is at most `ct`](hyp:ha); [for every `t : ℝ`, `|t|` is at most `ct` implies `F t` equals `g` almost everywhere under `μ`](hyp:hInv). Then [A finite-range variable time uses only a finite intersection of the fixed-time full-measure sets](goal). -/
lemma finite_range_substitution_ae (μ : Measure (Z₁ × Z₂))
    (F : ℝ → Z₁ × Z₂ → ℝ) (g : Z₁ × Z₂ → ℝ)
    (ψ : Z₁ → ℝ) (hfinite : (Set.range ψ).Finite) (a c ct : ℝ)
    (hc : |c| ≤ 1) (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct → F t =ᵐ[μ] g) :
    (fun z => F (a * ψ z.1 * c) z) =ᵐ[μ] g := by
  have hEach : ∀ y ∈ Set.range ψ, F (a * y * c) =ᵐ[μ] g := by
    rintro y ⟨x, rfl⟩
    apply hInv
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |a| * 1 * 1 := by gcongr; exact hψ x
      _ ≤ ct := by simpa only [mul_one] using ha
  have hAll := hfinite.eventually_all.mpr hEach
  filter_upwards [hAll] with z hz
  exact hz (ψ z.1) (Set.mem_range_self z.1)

omit [MeasurableSpace W] in
/-- Assume [finiteness `(Set.range ψ).Finite`](hyp:hfinite), and [the quantitative bound `|c| ≤ 1`](hyp:hc), and [the quantified bounds and implications `∀ x, |ψ x| ≤ 1`](hyp:hψ), and [the quantitative bound `|a| ≤ ct`](hyp:ha), and [almost-everywhere equality `∀ t : ℝ, |t| ≤ ct → rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) =ᵐ[μ] rawAlpha valueα p q`](hyp:hInv). Then [The raw auxiliary is unchanged almost everywhere after modulation of a scaled invariant direction and an affine perturbation](goal).

The conclusion in notation is `rawAlpha valueα (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a) (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) =ᵐ[μ] rawAlpha valueα p q`. -/
lemma scaled_alpha_invariant_ae (μ : Measure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (hfinite : (Set.range ψ).Finite) (c a ct : ℝ)
    (hc : |c| ≤ 1) (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      rawAlpha valueα (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) =ᵐ[μ] rawAlpha valueα p q) :
    rawAlpha valueα (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) =ᵐ[μ]
        rawAlpha valueα p q := by
  have h := finite_range_substitution_ae μ
    (fun t => rawAlpha valueα (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t)) (rawAlpha valueα p q)
    ψ hfinite a c ct hc hψ ha hInv
  filter_upwards [h] with z hz
  have hp : rawAlpha valueα
      (Definitions.affineDensity p (modulateRaw ψ (scaleRaw c d)).1 a)
      (Definitions.affineDensity q (modulateRaw ψ (scaleRaw c d)).2 a) z =
      rawAlpha valueα (Definitions.affineDensity p d.1 (a * ψ z.1 * c))
        (Definitions.affineDensity q d.2 (a * ψ z.1 * c)) z := by
    apply congrArg₂ (fun (f : Z₂ × W → ℝ) (g : Z₂ → ℝ) => valueα z.1 f g z.2)
    · funext zw
      dsimp only [Definitions.affineDensity, modulateRaw, scaleRaw]
      ring
    · funext z₂
      dsimp only [Definitions.affineDensity, modulateRaw, scaleRaw]
      ring
  exact hp.trans hz

/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [finiteness of the set `(range ψ)`](hyp:hfinite); [for every `(x : Z₁)`, the bound `|ψ x| ≤ 1`](hyp:hψ); [the bound `|a| ≤ ct`](hyp:ha); [for every `(t : ℝ)`, whenever the bound `|t| ≤ ct`, almost-everywhere equality of `rawGamma valueγ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)` and `rawGamma valueγ p q` under `μ₁.prod μ₂`](hyp:hInv), [The conclusion gives almost-everywhere equality of `rawGamma valueγ (Definitions.affineDensity p (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).1 a) (Definitions.affineDensity q (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).2 a)` and `rawGamma valueγ p q` under `μ₁.prod μ₂`](goal). -/
lemma normalized_gamma_invariant_ae
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (hfinite : (Set.range ψ).Finite) (a ct : ℝ)
    (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      rawGamma valueγ (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) =ᵐ[μ₁.prod μ₂] rawGamma valueγ p q) :
    rawGamma valueγ
      (Definitions.affineDensity p
        (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).1 a)
      (Definitions.affineDensity q
        (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).2 a) =ᵐ[μ₁.prod μ₂]
      rawGamma valueγ p q := by
  have hc := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d
  exact scaled_alpha_invariant_ae (μ₁.prod μ₂) p q (fun x f _ => valueγ x f)
    d ψ hfinite _ a ct (by simpa only [abs_of_pos hc.1] using hc.2) hψ ha hInv

/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [finiteness `(Set.range ψ).Finite`](hyp:hfinite), and [the quantified bounds and implications `∀ x, |ψ x| ≤ 1`](hyp:hψ), and [the quantitative bound `|a| ≤ ct`](hyp:ha), and [almost-everywhere equality `∀ t : ℝ, |t| ≤ ct → rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p q`](hyp:hInv). Then [The raw auxiliary is unchanged almost everywhere after modulation of the normalized invariant direction and an affine perturbation](goal).

The conclusion in notation is `rawAlpha valueα (Definitions.affineDensity p (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).1 a) (Definitions.affineDensity q (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).2 a) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p q`. -/
lemma normalized_alpha_invariant_ae
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (hfinite : (Set.range ψ).Finite) (a ct : ℝ)
    (hψ : ∀ x, |ψ x| ≤ 1) (ha : |a| ≤ ct)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      rawAlpha valueα (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα p q) :
    rawAlpha valueα
      (Definitions.affineDensity p
        (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).1 a)
      (Definitions.affineDensity q
        (modulateRaw ψ (normalizedRawDirection μ₁ μ₂ μW normG normK d)).2 a) =ᵐ[μ₁.prod μ₂]
      rawAlpha valueα p q := by
  have hc := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d
  exact scaled_alpha_invariant_ae (μ₁.prod μ₂) p q valueα d ψ hfinite _ a ct
    (by simpa only [abs_of_pos hc.1] using hc.2) hψ ha hInv

/-- Assume [`m` is positive](hyp:hm); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB). Then [The paired bump has finite range](goal). -/
lemma paired_bump_range_finite {m : ℕ} (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (signs : Fin m → Bool) :
    (Set.range (Definitions.GeneralPairedBump m hm B hB signs)).Finite := by
  apply ((Set.finite_singleton (1 : ℝ)).insert (-1)).subset
  rintro y ⟨x, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h := PairedBumpComponents.bump_square_one hm B hB signs x
  have hp : (Definitions.GeneralPairedBump m hm B hB signs x - 1) *
      (Definitions.GeneralPairedBump m hm B hB signs x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hzero | hzero
  · right; linarith
  · left; linarith

end Papers.GeneralFunctional.AEInvariantComponents


namespace Papers.GeneralFunctional.AEInvariantComponents

-- keep: Currently unused saved-checkpoint/API compatibility endpoint invariant_classes_give_raw_versions in AEInvariantComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q pRaw qRaw`)](hyp:hRaw); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P₀ Q₀ p₀ q₀`)](hyp:h₀). Then [On the same admissible probability laws, equality of either statistical nuisance class gives equality of its supplied raw versions almost everywhere](goal).

In notation: `(γClass P = γClass P₀ → Definitions.selectedGamma valueγ pRaw =ᵐ[μ₁.prod μ₂] Definitions.selectedGamma valueγ p₀) ∧ (αClass P Q = αClass P₀ Q₀ → Definitions.selectedAlpha valueα pRaw qRaw =ᵐ[μ₁.prod μ₂] Definitions.selectedAlpha valueα p₀ q₀)`. -/
lemma invariant_classes_give_raw_versions
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (P P₀ : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q Q₀ : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw p₀ : (Z₁ × Z₂) × W → ℝ) (qRaw q₀ : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q pRaw qRaw)
    (h₀ : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P₀ Q₀ p₀ q₀) :
    (γClass P = γClass P₀ →
      Definitions.selectedGamma valueγ pRaw =ᵐ[μ₁.prod μ₂]
        Definitions.selectedGamma valueγ p₀) ∧
    (αClass P Q = αClass P₀ Q₀ →
      Definitions.selectedAlpha valueα pRaw qRaw =ᵐ[μ₁.prod μ₂]
        Definitions.selectedAlpha valueα p₀ q₀) := by
  have hVersions := hOwner P Q pRaw qRaw hRaw
  have hBase := hOwner P₀ Q₀ p₀ q₀ h₀
  constructor
  · intro hClass
    have hv := hVersions.1
    rw [hClass] at hv
    exact selectedVersions_ae_eq (γClass P₀) _ _ hv hBase.1
  · intro hClass
    have hv := hVersions.2.1
    rw [hClass] at hv
    exact selectedVersions_ae_eq (αClass P₀ Q₀) _ _ hv hBase.2.1

end Papers.GeneralFunctional.AEInvariantComponents


