module
public import Papers.GeneralFunctional.Case1RiskComponents
public import Papers.GeneralFunctional.Helpers.ATEReadings
public import Papers.GeneralFunctional.Helpers.ExampleTargets
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.DomainScopeComponents


/-- For [coordinate and outcome references](hyp:μ₁,μ₂,μW), [anchor density functions](hyp:p,q), [a slice target map](hyp:Φ), [two raw directions](hyp:d₀,d₁), and [a paired cell family](hyp:B), [the source selected-partition condition](goal) requires a dyadic total cell count 2*m=2^r with positive exponent, together with the complete original partition property. It retains all eight balanced weights and their exact integrals: three training, three target, and two first slice derivatives. -/
-- @node: ass:case1-selected-partition
def DyadicCase1SelectedPartition {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) {m : ℕ}
    (B : Fin m × Bool → Set Z₁) : Prop :=
  (∃ r : ℕ, 1 ≤ r ∧ 2*m = 2^r) ∧
    Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ d₀ d₁ B

/-- For [references](hyp:μ₁,μ₂,μW), [anchor densities](hyp:p,q), [a slice target map](hyp:Φ), [raw directions](hyp:d₀,d₁), and [paired cells](hyp:B), [the source dyadic partition condition](hyp:h) implies [the complete existing selected-partition condition](goal). All eight balances and the same cell sets remain available to the existing feasibility, gap and Hellinger proofs. -/
lemma dyadic_partition_forget {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) {m : ℕ}
    (B : Fin m × Bool → Set Z₁)
    (h : DyadicCase1SelectedPartition μ₁ μ₂ μW p q Φ d₀ d₁ B) :
    Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ d₀ d₁ B := h.2

/-- For [references](hyp:μ₁,μ₂,μW), [density functions](hyp:p,q), [a slice target map](hyp:Φ), [directions](hyp:d₀,d₁), [a natural exponent](hyp:k), and [paired cells with 2^k pairs](hyp:B), [the complete old partition certificate](hyp:h) gives [the source dyadic certificate for those same cells](goal). The total cell count is 2^(k+1), with exponent at least one. No partition or balance is reconstructed. -/
lemma dyadic_partition_of_power {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (k : ℕ)
    (B : Fin (2^k) × Bool → Set Z₁)
    (h : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ d₀ d₁ B) :
    DyadicCase1SelectedPartition μ₁ μ₂ μW p q Φ d₀ d₁ B := by
  refine ⟨⟨k+1,by omega,?_⟩,h⟩
  simp only [Nat.pow_succ,Nat.mul_comm]

/-- For [references](hyp:μ₁,μ₂,μW) with [the original slicing nondegeneracy condition](hyp:hNontrivial), fix [training and target densities](hyp:p,q), [a slice target](hyp:Φ), [directions](hyp:d,e), and [an exponent](hyp:k). Assume [density integrability](hyp:hp,hq), [training-direction integrability](hyp:hdG,heG), [target-direction integrability](hyp:hdK,heK), and [integrability of both first slice-derivative weights](hyp:hvD,hvE). [A paired dyadic partition satisfies all eight original balances](goal). The proof invokes the existing constructor at k, keeps its returned cells and balances, and supplies the source total-cell-count certificate. -/
theorem selected_dyadic_partition_from_integrable_weights {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (hNontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (hp : Integrable p ((μ₁.prod μ₂).prod μW)) (hq : Integrable q (μ₁.prod μ₂))
    (hdG : Integrable d.1 ((μ₁.prod μ₂).prod μW)) (heG : Integrable e.1 ((μ₁.prod μ₂).prod μW))
    (hdK : Integrable d.2 (μ₁.prod μ₂)) (heK : Integrable e.2 (μ₁.prod μ₂))
    (hvD : Integrable (sliceTargetFirst Φ p q d) μ₁) (hvE : Integrable (sliceTargetFirst Φ p q e) μ₁) (k : ℕ) :
    ∃ B : Fin (2^k) × Bool → Set Z₁, DyadicCase1SelectedPartition μ₁ μ₂ μW p q Φ d e B := by
  obtain ⟨B,hB⟩ := Case1RiskComponents.selected_partition_from_integrable_weights
    μ₁ μ₂ μW hNontrivial p q Φ d e hp hq hdG heG hdK heK hvD hvE k
  exact ⟨B,dyadic_partition_of_power μ₁ μ₂ μW p q Φ d e k B hB⟩


/-- For [two nonnegative radius sequences](hyp:εm,εg) and [a fixed real bound](hyp:c), [the source small-radius condition](goal) requires both radii to be at most c for all sufficiently large natural sample indices. It applies the existing scalar Pin7 condition at those indices and permits failures before the eventual threshold. -/
def EventualPin7 (εm εg : ℕ → ℝ≥0) (c : ℝ) : Prop :=
  ∀ᶠ N in atTop, Assumptions.Pin7 (εm N) (εg N) c

/-- For [nonnegative radius sequences](hyp:εm,εg) and [a real bound](hyp:c) with [positive value](hyp:hc), [vanishing of both radius sequences](hyp:hV) implies [the source eventual small-radius condition](goal). The same c bounds both sequences after one common sufficiently large index. No pointwise upper bound at early indices or additional floor condition is required. -/
lemma eventual_pin7_of_vanish (εm εg : ℕ → ℝ≥0) (c : ℝ) (hc : 0 < c)
    (hV : Assumptions.TolerancesVanish (fun N => (εm N : ℝ)) (fun N => (εg N : ℝ))) :
    EventualPin7 εm εg c := by
  have hm : ∀ᶠ N in atTop, (εm N : ℝ) < c := hV.1.eventually (Iio_mem_nhds hc)
  have hg : ∀ᶠ N in atTop, (εg N : ℝ) < c := hV.2.eventually (Iio_mem_nhds hc)
  filter_upwards [hm,hg] with N hmN hgN
  exact ⟨hmN.le,hgN.le⟩

/-- For [two radius sequences](hyp:εm,εg) and [a bound](hyp:c), [the eventual condition is equivalent to existence of one natural threshold after which the original scalar condition holds at every index](goal). This exposes the same sufficiently-large-index quantifiers used in the source. -/
lemma eventual_pin7_iff_threshold (εm εg : ℕ → ℝ≥0) (c : ℝ) :
    EventualPin7 εm εg c ↔ ∃ N₀ : ℕ, ∀ N ≥ N₀, Assumptions.Pin7 (εm N) (εg N) c :=
  eventually_atTop


/-- For [a covariate dimension](hyp:K) with [the source positive-dimension certificate](hyp:_hK), [the LOD reference measure](goal) is the original cube Lebesgue reference times counting measures on treatment and response. The source interface accepts K at least one; it does not change the original measure formula or require candidate covariate marginals to equal the reference. -/
-- @node: def:lod-reference-measure
noncomputable def LodReferenceMeasure (K : ℕ) (_hK : 1 ≤ K) :
    Measure ((AteCube K × Bool) × Bool) := Definitions.LodReferenceMeasure K

/-- For [a dimension](hyp:K) with [positive-dimension certificate](hyp:hK), [the source LOD reference equals the original generic reference value](goal). The equality is definitional. The generic factory remains available, including its mathematically valid zero-dimensional construction used outside this source domain. -/
lemma lod_reference_value_eq (K : ℕ) (hK : 1 ≤ K) :
    LodReferenceMeasure K hK = Definitions.LodReferenceMeasure K := rfl

end Papers.GeneralFunctional.DomainScopeComponents

#print axioms Papers.GeneralFunctional.DomainScopeComponents.DyadicCase1SelectedPartition
#print axioms Papers.GeneralFunctional.DomainScopeComponents.dyadic_partition_forget
#print axioms Papers.GeneralFunctional.DomainScopeComponents.dyadic_partition_of_power
#print axioms Papers.GeneralFunctional.DomainScopeComponents.selected_dyadic_partition_from_integrable_weights
#print axioms Papers.GeneralFunctional.DomainScopeComponents.EventualPin7
#print axioms Papers.GeneralFunctional.DomainScopeComponents.eventual_pin7_of_vanish
#print axioms Papers.GeneralFunctional.DomainScopeComponents.eventual_pin7_iff_threshold
#print axioms Papers.GeneralFunctional.DomainScopeComponents.LodReferenceMeasure
#print axioms Papers.GeneralFunctional.DomainScopeComponents.lod_reference_value_eq
