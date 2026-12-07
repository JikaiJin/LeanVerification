module
public import Papers.CateLrNov22.Prior.Helpers.Experiments
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Causalean.Stat.Minimax.LeCam
public import Causalean.Stat.Minimax.BretagnolleHuber

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X]
/-- For [measures P](hyp:P) and [Q](hyp:Q) on [a common measurable space](hyp:X), their [total variation distance](goal)
is the real-valued total variation distance on their common measurable space. -/
def total_variation (P Q : Measure X) : ℝ := Causalean.Stat.tvDist P Q
/-- For [measures P](hyp:P) and [Q](hyp:Q) on [a common measurable space](hyp:X), the [probability-law assumption](goal)
requires [P to be a probability measure](step:1) and [Q to be a probability measure](step:2). -/
def assumption_pin_21 (P Q : Measure X) : Prop := IsProbabilityMeasure P ∧ IsProbabilityMeasure Q
/-- For [two targets](hyp:T0,T1) and [a testing threshold Δ](hyp:Delta), the
[target separation assumption](goal) requires [Δ to be nonnegative](step:1) and
[the distance between the targets to be at least twice Δ](step:2). -/
def assumption_fano_method_target_separation {T : Type*} [PseudoMetricSpace T]
    (T0 T1 : T) (Delta : ℝ) : Prop := 0 ≤ Delta ∧ 2*Delta ≤ dist T0 T1
/-- For a Markov kernel and a sample size, [the law of independent draws from
the kernel is measurable as a function of the common index](goal). -/
@[fun_prop] lemma sampleKernel_measurable {I : Type*} [MeasurableSpace I] (K : Kernel I X) [IsMarkovKernel K] (n : ℕ) :
    Measurable (fun i => sampleLaw (K i) n) := by
  let (i : I) : IsProbabilityMeasure (sampleLaw (K i) n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => K i))
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  have hms : ∀ j, MeasurableSet (s j) := fun j => hs j (Set.mem_univ j)
  simp only [sampleLaw, Measure.pi_pi]
  exact Finset.measurable_prod _ fun j _ => K.measurable_coe (hms j)
/-- For [a Markov kernel](hyp:K) with observations in [a measurable space](hyp:X)
and [a sample size n](hyp:n), the
[sample kernel](goal) assigns to each index the law of n independent draws
from that index's observation law. -/
def sampleKernel {I : Type*} [MeasurableSpace I] (K : Kernel I X) [IsMarkovKernel K] (n : ℕ) : Kernel I (Fin n → X) :=
  ⟨fun i => sampleLaw (K i) n, sampleKernel_measurable K n⟩
/-- For [an index measure](hyp:pi), [a Markov observation kernel](hyp:K) on
[a measurable observation space](hyp:X), and
[a sample size n](hyp:n), the [mixture sample law](goal) integrates the law of
n independent observations conditional on one common index against the index measure. -/
def mixtureSample {I : Type*} [MeasurableSpace I] (pi : Measure I) (K : Kernel I X) [IsMarkovKernel K] (n : ℕ) :
    Measure (Fin n → X) := (sampleKernel K n) ∘ₘ pi
/-- On [a covariate space](hyp:X), for [a covariate measure](hyp:PX), [a norm exponent r](hyp:r), [a family size J](hyp:J),
[J RKHS functions](hyp:psi), [lower](hyp:cR) and [upper L² comparison constants](hyp:CR),
[a signed-sum norm constant Γ](hyp:Gamma), and [a Hilbert energy constant Λ](hyp:Lambda),
the [flat family condition](goal) requires [every real linear combination to have finite
L² norm and squared L² norm between the comparison constants times its coefficient
square sum](step:1), [every sign combination to have Lr norm at most Γ√J, with
this bound nonnegative](step:2), and [every sign combination to have squared RKHS
norm at most ΛJ](step:3). -/
def flat_family {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (PX : Measure X) (r : ℝ≥0∞) (J : ℕ) (psi : Fin J → H)
    (cR CR Gamma Lambda : ℝ) : Prop :=
  (∀ b : Fin J → ℝ, eLpNorm (fun x => (∑ k, b k • psi k) x) 2 PX < ⊤ ∧
    cR*(∑ k, b k^2) ≤ kernelNorm PX 2 (∑ k, b k • psi k)^2 ∧
    kernelNorm PX 2 (∑ k, b k • psi k)^2 ≤ CR*(∑ k, b k^2)) ∧
  (∀ omega : Fin J → Bool, 0 ≤ Gamma*Real.sqrt J ∧
    normBound PX r (fun x => (∑ k, sign (omega k) • psi k) x)
      (Gamma*Real.sqrt J)) ∧
  ∀ omega : Fin J → Bool, ‖∑ k, sign (omega k) • psi k‖^2 ≤ Lambda*J
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
/-- On [a covariate space](hyp:X), in [an RKHS](hyp:H), for [a covariate measure](hyp:PX), [a norm exponent r](hyp:r), [an RKHS radius](hyp:R0),
[an essential supremum bound](hyp:cInfinity), and [an Lr radius](hyp:t), the
[auxiliary function class](goal) consists of RKHS functions whose RKHS norm,
population Lr norm, and essential supremum are bounded by the respective radii,
using the nonnegative parts of the Lr and essential supremum bounds. -/
def auxiliaryClass (PX : Measure X) (r : ℝ≥0∞) (R0 cInfinity t : ℝ) : Set H :=
  {f | ‖f‖ ≤ R0 ∧ normBound PX r (fun x => f x) t ∧ normBound PX ⊤ (fun x => f x) cInfinity}
/-- On [a covariate space](hyp:X), for functions in [an RKHS](hyp:H),
for [a covariate measure](hyp:PX), [a norm exponent r](hyp:r), [an RKHS radius](hyp:R0),
[an essential supremum bound](hyp:cInfinity), [an Lr radius](hyp:t), [a KL constant](hyp:CKL),
[a sample size n](hyp:n), and [function-indexed observation measures](hyp:P), the
[localized KL assumption](goal) requires [a positive KL constant](step:1) and
[the KL divergence between the n-fold laws of any two functions in the auxiliary
class to be at most the KL constant times n times their squared population L² distance,
converted to a nonnegative extended real](step:2). -/
def assumption_localized_rkhs_packing_kl {Z : Type*} [MeasurableSpace Z]
    (PX : Measure X) (r : ℝ≥0∞) (R0 cInfinity t CKL : ℝ) (n : ℕ) (P : H → Measure Z) : Prop :=
  0 < CKL ∧ ∀ f ∈ auxiliaryClass PX r R0 cInfinity t, ∀ g ∈ auxiliaryClass PX r R0 cInfinity t,
    klDiv (sampleLaw (P f) n) (sampleLaw (P g) n) ≤
      ENNReal.ofReal (CKL*n*kernelNorm PX 2 (f-g)^2)
/-- On [a covariate space](hyp:X), for functions in [an RKHS](hyp:H),
for [a covariate measure](hyp:PX), [a norm exponent r](hyp:r), [a sample size n](hyp:n),
[a family size J](hyp:J), [J RKHS functions](hyp:psi), [lower](hyp:cR) and
[upper L² comparison constants](hyp:CR), [a signed-sum constant Γ](hyp:Gamma),
[an energy constant Λ](hyp:Lambda), and [a radius Rstar](hyp:Rstar), the
[localized family assumption](goal) requires [J to be at least one](step:1),
[a positive lower comparison constant](step:2), [a positive upper comparison constant](step:3),
[positive Γ](step:4), [positive Λ](step:5), [the flat family condition with these
constants](step:6), and [JΛ to be at most n times Rstar squared](step:7). -/
def assumption_localized_rkhs_packing_family (PX : Measure X) (r : ℝ≥0∞)
    (n J : ℕ) (psi : Fin J → H) (cR CR Gamma Lambda Rstar : ℝ) : Prop :=
  1 ≤ J ∧ 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < Lambda ∧
  flat_family PX r J psi cR CR Gamma Lambda ∧ (J : ℝ)*Lambda ≤ n*Rstar^2
/-- On [a covariate space](hyp:X), for functions in [an RKHS](hyp:H),
for [a covariate measure](hyp:PX), [a norm exponent r](hyp:r), [a size J](hyp:J),
[J RKHS functions](hyp:psi), [lower](hyp:cR) and [upper L² constants](hyp:CR),
[a signed-sum constant Γ](hyp:Gamma), and [an energy constant Λ](hyp:Lambda),
the [family assumption](goal) is the flat family condition with those constants. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def assumption_pin_24 (PX : Measure X) (r : ℝ≥0∞) (J : ℕ) (psi : Fin J → H)
    (cR CR Gamma Lambda : ℝ) : Prop := flat_family PX r J psi cR CR Gamma Lambda
/-- For [a norm exponent r](hyp:r), [an overlap margin](hyp:c), [an outcome radius](hyp:eg),
[a propensity radius](hyp:em), and [an operator on population L² functions](hyp:proj),
the [product lower-bound quantity](goal) is one quarter of the supremum of the
norm of the operator applied to the candidate target with propensity one half
and treated outcome regression twice the product of the two perturbations,
over perturbations satisfying the lower-experiment norm and measurability constraints. -/
def generic_product_lower {d : ℕ} (r : ℝ≥0∞) (c eg em : ℝ)
    (proj : L2 (cubeMeasure d) → L2 (cubeMeasure d)) : ℝ≥0∞ :=
  (1/4 : ℝ≥0∞) * ⨆ u : Cube d → ℝ, ⨆ v : Cube d → ℝ,
    ⨆ (_ : assumption_lr_lower_constraints r c eg em u v),
      ENNReal.ofReal ‖proj (candidateTarget (fun _ => 1/2,
        fun a x => if a then 2*u x*v x else 0))‖
/-- For [a Boolean vector](hyp:omega) and [a second Boolean vector](hyp:omega'),
their [Hamming distance](goal) is the number of coordinates where they differ. -/
def hamming {J : ℕ} (omega omega' : Fin J → Bool) : ℕ :=
  (Finset.univ.filter (fun j => omega j ≠ omega' j)).card
/-- For [targets indexed by Boolean vectors](hyp:target) and [a separation constant b](hyp:b),
the [hypercube target separation assumption](goal) requires [b to be positive](step:1)
and [every target distance to be at least b times the square root of the Hamming
distance between its indices](step:2). -/
def assumption_hypercube_prob_separation {T : Type*} [PseudoMetricSpace T]
    {J : ℕ} (target : (Fin J → Bool) → T) (b : ℝ) : Prop :=
  0 < b ∧ ∀ omega omega', b*Real.sqrt (hamming omega omega') ≤ dist (target omega) (target omega')
/-- On [a measurable observation space](hyp:X), for [measures indexed by Boolean vectors](hyp:P) and [a testing margin γ](hyp:gamma),
the [neighboring-law assumption](goal) requires [at least one coordinate](step:1),
[positive γ](step:2), [γ less than one half](step:3), and [total variation distance
at most one quarter of one minus twice γ for every pair differing in exactly one
coordinate](step:4). -/
def assumption_hypercube_prob_neighbors {J : ℕ} (P : (Fin J → Bool) → Measure X) (gamma : ℝ) : Prop :=
  1 ≤ J ∧ 0 < gamma ∧ gamma < 1/2 ∧ ∀ omega omega', hamming omega omega' = 1 →
    total_variation (P omega) (P omega') ≤ (1-2*gamma)/4
end
end Papers.CateLrNov22.Prior
