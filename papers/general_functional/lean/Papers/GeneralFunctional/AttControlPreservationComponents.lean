module

public import Papers.GeneralFunctional.AttLawComponents

public section
open MeasureTheory
namespace Papers.GeneralFunctional.AttControlPreservationComponents

/-- With [`p` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [`fun o => p o + t * ψ o.1 * g o` representing the density of `Q` relative to `(μX.prod Measure.count)`](hyp:hq); [for almost every `o` under `(μX.prod Measure.count).restrict {o | o.2.1 = true}`, the equality `g o = 0`](hyp:hg), [Any represented affine direction vanishing on the treated event preserves the actual treated observation restriction under every covariate modulation](goal). -/
lemma affine_treated_restriction {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P Q : ProbabilityMeasure (X × (Bool × Bool)))
    (p g : X × (Bool × Bool) → ℝ) (ψ : X → ℝ) (t : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Q
      (fun o => p o + t*ψ o.1*g o))
    (hg : ∀ᵐ o ∂(μX.prod (Measure.count : Measure (Bool × Bool))).restrict {o | o.2.1 = true},g o=0) :
    (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true} =
      (Q : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true} := by
  apply AttLawComponents.represented_restrict_eq _ P Q p _ hp hq _
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
  filter_upwards [hg] with o ho
  simp only [ho,mul_zero,add_zero]

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) P p`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μX.prod Measure.count) Q fun o => p o + t * ψ o.1 * g o`)](hyp:hq); [the almost-everywhere identities `∀ᵐ (o : X × Bool × Bool) ∂(μX.prod Measure.count).restrict {o | o.2.1 = true}, g o = 0`](hyp:hg); [positivity of `↑P {o | o.2.1 = true}`](hyp:hP). Then [At positive treated mass the same represented affine direction and arbitrary modulation preserve the actual coupled ATT target law](goal).

In notation: `attTargetLaw P = attTargetLaw Q`. -/
lemma affine_target_preservation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P Q : ProbabilityMeasure (X × (Bool × Bool)))
    (p g : X × (Bool × Bool) → ℝ) (ψ : X → ℝ) (t : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Q
      (fun o => p o + t*ψ o.1*g o))
    (hg : ∀ᵐ o ∂(μX.prod (Measure.count : Measure (Bool × Bool))).restrict {o | o.2.1 = true},g o=0)
    (hP : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}) :
    attTargetLaw P = attTargetLaw Q :=
  AttLawComponents.target_eq_of_treated_restrict_eq P Q hP
    (affine_treated_restriction μX P Q p g ψ t hp hq hg)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint affine_treated_conditioning_preservation in AttControlPreservationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p`](hyp:hp), and [the density representation `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Q (fun o => p o + t*ψ o.1*g o)`](hyp:hq), and [the almost-everywhere identities `∀ᵐ o ∂(μX.prod (Measure.count : Measure (Bool × Bool))).restrict {o | o.2.1 = true},g o=0`](hyp:hg). Then [The entire treated conditional observation measure is unchanged by those affine directions including its treated outcome mean](goal).

The conclusion in notation is `(↑P {o | o.2.1 = true})⁻¹ • (↑P).restrict {o | o.2.1 = true} = (↑Q {o | o.2.1 = true})⁻¹ • (↑Q).restrict {o | o.2.1 = true}`. -/
lemma affine_treated_conditioning_preservation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P Q : ProbabilityMeasure (X × (Bool × Bool)))
    (p g : X × (Bool × Bool) → ℝ) (ψ : X → ℝ) (t : ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Q
      (fun o => p o + t*ψ o.1*g o))
    (hg : ∀ᵐ o ∂(μX.prod (Measure.count : Measure (Bool × Bool))).restrict {o | o.2.1 = true},g o=0) :
    ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
        (P : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true} =
      ((Q : Measure (X × (Bool × Bool))) {o | o.2.1 = true})⁻¹ •
        (Q : Measure (X × (Bool × Bool))).restrict {o | o.2.1 = true} :=
  AttLawComponents.conditioned_measure_eq_of_restrict_eq P Q _
    (affine_treated_restriction μX P Q p g ψ t hp hq hg)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint candidate_affine_target_preservation in AttControlPreservationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`l` is positive](hyp:hl); [`P` belongs to `applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r l u`](hyp:hP); [`p` represents the density of `P` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hp); [`(fun o => p o + t*ψ o.1*g o)` represents the density of `Q` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hq); [for almost every `o ∂(μX.prod (Measure.count : Measure (Bool × Bool))).restrict {o | o.2.1 = true}`, `g o` equals `0`](hyp:hg). Then [The original positive local candidate class supplies the treated mass condition for actual target preservation by arbitrary modulated control directions](goal). -/
lemma candidate_affine_target_preservation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P Q : ProbabilityMeasure (X × (Bool × Bool)))
    (phat p g : X × (Bool × Bool) → ℝ) (ψ : X → ℝ) (t r l u : ℝ) (hl : 0 < l)
    (hP : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r l u)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (hq : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Q
      (fun o => p o + t*ψ o.1*g o))
    (hg : ∀ᵐ o ∂(μX.prod (Measure.count : Measure (Bool × Bool))).restrict {o | o.2.1 = true},g o=0) :
    attTargetLaw P = attTargetLaw Q :=
  affine_target_preservation μX P Q p g ψ t hp hq hg
    (AttLawComponents.candidate_treated_positive μX phat r l u hl P hP)

end Papers.GeneralFunctional.AttControlPreservationComponents
