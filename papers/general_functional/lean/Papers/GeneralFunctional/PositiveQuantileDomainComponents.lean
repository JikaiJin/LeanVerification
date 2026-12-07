module

public import Papers.GeneralFunctional.Helpers.Univariate
public import Papers.GeneralFunctional.EqdAnchorComponents

@[expose] public section

open MeasureTheory

namespace Papers.GeneralFunctional.PositiveQuantileDomainComponents

/-- For a [baseline density](hyp:p), an [interior quantile level](hyp:q,hq), and a [positive lower bound](hyp:lp) satisfying the [source regular-density conditions](hyp:hdensity), [the source quantile](goal) is exactly the existing generalized inverse; the source conditions guarantee uniqueness. -/
-- @node: def:univariate-quantile
noncomputable def sourceQuantile (p : ℝ → ℝ) (q lp : ℝ)
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : ℝ :=
  Definitions.UnivariateQuantile p q hdensity.1 hq

/-- For a [baseline function](hyp:p), [quantile level](hyp:q), and [lower bound](hyp:lp), under the [regular-density condition](hyp:hdensity) and [interior level condition](hyp:hq), [the qualified quantile equals the original numerical definition](goal). -/
lemma source_quantile_value_eq (p : ℝ → ℝ) (q lp : ℝ)
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    sourceQuantile p q lp hdensity hq =
      Definitions.UnivariateQuantile p q hdensity.1 hq := rfl

/-- For a [baseline function](hyp:p), [level](hyp:q), and [lower bound](hyp:lp), assume the [source density conditions](hyp:hdensity) and [interior level](hyp:hq). [The chosen quantile is the unique cumulative-integral root on the complete closed unit interval and lies in its interior](goal); the proof reuses the existing positive-density root theorem. -/
lemma source_quantile_unique (p : ℝ → ℝ) (q lp : ℝ)
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let a := sourceQuantile p q lp hdensity hq
    a ∈ Set.Ioo (0 : ℝ) 1 ∧ (∫ y in (0 : ℝ)..a, p y) = q ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, (∫ u in (0 : ℝ)..y, p u) = q → y = a := by
  have h := EqdAnchorComponents.positive_density_quantile_root
    hdensity.2.1.continuousOn
    (fun y hy => hdensity.2.2.1.trans_le (hdensity.2.2.2 y hy)) q hq
  simp only [hdensity.1.2.2, div_one, mul_one] at h
  change sourceQuantile p q lp hdensity hq ∈ Set.Ioo (0 : ℝ) 1 ∧ _
  refine ⟨h.1, h.2.1, ?_⟩
  intro y hy heq
  have hy0 : 0 < y := by
    by_contra hn
    have he : y = 0 := le_antisymm (le_of_not_gt hn) hy.1
    subst y
    simp only [intervalIntegral.integral_same] at heq
    linarith [hq.1]
  have hy1 : y < 1 := by
    by_contra hn
    have he : y = 1 := le_antisymm hy.2 (le_of_not_gt hn)
    subst y
    rw [hdensity.1.2.2] at heq
    linarith [hq.2]
  exact h.2.2 y ⟨hy0,hy1⟩ heq

/-- For [baseline and perturbation functions](hyp:p,deltaBar), an [amplitude](hyp:eta), and [level](hyp:q), assume [continuity of both functions](hyp:hp,hd), [validity of the actual perturbed density](hyp:hperturbed), and an [interior level](hyp:hq). [The existing perturbed generalized inverse lies inside the unit interval and solves the cumulative-integral equation](goal), without strict positivity of the perturbed density. -/
lemma perturbed_quantile_level (p deltaBar : ℝ → ℝ) (eta q : ℝ)
    (hp : ContinuousOn p (Set.Icc (0 : ℝ) 1))
    (hd : ContinuousOn deltaBar (Set.Icc (0 : ℝ) 1))
    (hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let z := Definitions.AlphaInvariantPerturbedQuantile p deltaBar eta q hperturbed hq
    z ∈ Set.Ioo (0 : ℝ) 1 ∧ (∫ y in (0 : ℝ)..z, p y + eta * deltaBar y) = q := by
  exact UnivariateInvariantComponents.density_quantile_level _
    (hp.add (continuousOn_const.mul hd)) hperturbed.2.2 q hq

/-- Under the [regular positive baseline condition](hyp:hdensity), [interior level](hyp:hq), [local interval](hyp:hinterval), and [matching extension conditions](hyp:hextension), let [the proposed perturbed quantile](hyp:z) satisfy the [local location condition](hyp:hlocation) and [actual perturbed cumulative-integral equation](hyp:hroot). [The density at that root equals the baseline density at its quantile](goal); no uniqueness of perturbed roots is required. -/
lemma invariant_at_any_local_root
    {p deltaBar : ℝ → ℝ} {q lp rl ru eta : ℝ}
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru)
    (hextension : Assumptions.AlphaInvariantExtension p deltaBar
      (Definitions.UnivariateQuantile p q hdensity.1 hq) rl ru)
    (z : ℝ) (hlocation : z ∈ Set.Icc rl ru)
    (hroot : (∫ y in (0 : ℝ)..z, p y + eta * deltaBar y) = q) :
    p z + eta * deltaBar z =
      p (Definitions.UnivariateQuantile p q hdensity.1 hq) := by
  let a := Definitions.UnivariateQuantile p q hdensity.1 hq
  let D := (Definitions.AlphaInvariantDelta p a).1
  let d := (Definitions.AlphaInvariantDelta p a).2
  have hz : z ∈ Set.Icc rl ru := hlocation
  have hsub : Set.Icc rl ru ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hinterval.1.le hinterval.2.2.2.le
  have ha : a ∈ Set.Icc rl ru := ⟨hinterval.2.1.le,hinterval.2.2.1.le⟩
  have hD : ∀ y ∈ Set.Icc rl ru, HasDerivWithinAt D (d y) (Set.Icc rl ru) y :=
    alphaInvariantDelta_hasDerivWithinAt p q lp rl ru hdensity hq hinterval
  have hBar := UnivariateInvariantComponents.matching_extension_integral D d deltaBar rl ru hinterval.1.le hinterval.2.2.2.le
    (hinterval.2.1.trans hinterval.2.2.1) hD hextension.1.continuousOn hextension.2.1 hextension.2.2.1 z hz
  have hBase := UnivariateInvariantComponents.density_quantile_level p hdensity.2.1.continuousOn hdensity.1.2.2 q hq
  have hBaseRoot : (∫ y in (0 : ℝ)..a, p y) = q := hBase.2
  have hPertRoot := hroot
  have hz01 := hsub hz
  have ha01 := hsub ha
  have hiP : IntervalIntegrable p volume (0 : ℝ) z :=
    (hdensity.2.1.continuousOn.mono (Set.Icc_subset_Icc le_rfl hz01.2)).intervalIntegrable_of_Icc hz01.1
  have hiA : IntervalIntegrable p volume (0 : ℝ) a :=
    (hdensity.2.1.continuousOn.mono (Set.Icc_subset_Icc le_rfl ha01.2)).intervalIntegrable_of_Icc ha01.1
  have hiBar : IntervalIntegrable deltaBar volume (0 : ℝ) z :=
    (hextension.1.continuousOn.mono (Set.Icc_subset_Icc le_rfl hz01.2)).intervalIntegrable_of_Icc hz01.1
  rw [intervalIntegral.integral_add hiP (hiBar.const_mul eta),intervalIntegral.integral_const_mul,hBar] at hPertRoot
  have hDiff := intervalIntegral.integral_interval_sub_left hiP hiA
  rw [hBaseRoot] at hDiff
  have hEta : eta * D z = -(∫ y in a..z, p y) := by linarith
  have hIdentity := UnivariateInvariantComponents.removable_ratio_identity p a rl ru (hdensity.2.1.continuousOn.mono hsub)
    (fun y hy => hdensity.2.2.1.trans_le (hdensity.2.2.2 y (hsub hy))) ha z hz
  change Definitions.AlphaInvariantLambda p a z * (∫ y in a..z, p y) = p z - p a at hIdentity
  have hMatch := hextension.2.1 z hz
  change deltaBar z = Definitions.AlphaInvariantLambda p a z * D z at hMatch
  change p z + eta * deltaBar z = p a
  rw [hMatch]
  calc
    p z + eta * (Definitions.AlphaInvariantLambda p a z * D z) =
      p z + Definitions.AlphaInvariantLambda p a z * (eta * D z) := by ring
    _ = p z + Definitions.AlphaInvariantLambda p a z * (-(∫ y in a..z, p y)) := by rw [hEta]
    _ = p a := by nlinarith [hIdentity]


/-- For [baseline and perturbation functions](hyp:p,deltaBar), [amplitude and quantile level](hyp:eta,q), and [any supplied root](hyp:z), assume [a valid perturbed density](hyp:_hperturbed), an [interior level](hyp:_hq), [physical-domain membership](hyp:_hz), and the [cumulative-integral equation](hyp:_hroot). [The source perturbed quantile](goal) is that supplied root, retaining arbitrary quantile witnesses when the distribution function has a flat interval. -/
noncomputable def sourcePerturbedQuantile (p deltaBar : ℝ → ℝ) (eta q z : ℝ)
    (_hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (_hq : q ∈ Set.Ioo (0 : ℝ) 1) (_hz : z ∈ Set.Icc (0 : ℝ) 1)
    (_hroot : (∫ y in (0 : ℝ)..z, p y + eta * deltaBar y) = q) : ℝ := z

/-- For [baseline and perturbation functions](hyp:p,deltaBar), [amplitude and level](hyp:eta,q), [continuity conditions](hyp:hp,hd), a [valid perturbed density](hyp:hperturbed), and an [interior level](hyp:hq), [the existing generalized inverse supplies an admissible source quantile with exactly the same value](goal). This retains the previous canonical choice as one allowed witness. -/
lemma canonical_is_source_perturbed_quantile
    (p deltaBar : ℝ → ℝ) (eta q : ℝ)
    (hp : ContinuousOn p (Set.Icc (0 : ℝ) 1))
    (hd : ContinuousOn deltaBar (Set.Icc (0 : ℝ) 1))
    (hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let z := Definitions.AlphaInvariantPerturbedQuantile p deltaBar eta q hperturbed hq
    ∃ hz : z ∈ Set.Icc (0 : ℝ) 1,
      ∃ hr : (∫ y in (0 : ℝ)..z, p y + eta * deltaBar y) = q,
        sourcePerturbedQuantile p deltaBar eta q z hperturbed hq hz hr = z := by
  have h := perturbed_quantile_level p deltaBar eta q hp hd hperturbed hq
  exact ⟨⟨h.1.1.le,h.1.2.le⟩, h.2, rfl⟩

/-- For [baseline and perturbation functions](hyp:p,deltaBar), [amplitude, level, lower bound and interval endpoints](hyp:eta,q,lp,rl,ru), and [arbitrary baseline and perturbed quantiles](hyp:yq,yEta), assume [regular positive baseline density](hyp:hdensity), [interior level](hyp:hq), [baseline physical membership and cumulative equation](hyp:hyq,hBaseRoot), [the local interval and extension](hyp:hinterval,hextension), [valid perturbed density](hyp:_hperturbed), and [the perturbed root equation and local location](hyp:hPertRoot,hlocation). [The perturbed density at its chosen quantile equals the baseline density at its chosen quantile](goal), for every supplied pair of witnesses. -/
-- @node: lem:alpha-invariant-perturbation
lemma source_perturbation_arbitrary_quantiles
    (p deltaBar : ℝ → ℝ) (eta q lp rl ru yq yEta : ℝ)
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hyq : yq ∈ Set.Icc (0 : ℝ) 1)
    (hBaseRoot : (∫ y in (0 : ℝ)..yq, p y) = q)
    (hinterval : Assumptions.AlphaInvariantInterval rl yq ru)
    (hextension : Assumptions.AlphaInvariantExtension p deltaBar yq rl ru)
    (_hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hPertRoot : (∫ y in (0 : ℝ)..yEta, p y + eta * deltaBar y) = q)
    (hlocation : Assumptions.AlphaInvariantQuantileLocation yEta rl ru) :
    p yEta + eta * deltaBar yEta = p yq := by
  have heq := (source_quantile_unique p q lp hdensity hq).2.2 yq hyq hBaseRoot
  change yq = Definitions.UnivariateQuantile p q hdensity.1 hq at heq
  subst yq
  exact invariant_at_any_local_root hdensity hq hinterval hextension yEta hlocation hPertRoot

end Papers.GeneralFunctional.PositiveQuantileDomainComponents

#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.sourceQuantile
#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.source_quantile_value_eq
#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.source_quantile_unique
#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.perturbed_quantile_level
#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.invariant_at_any_local_root
#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.sourcePerturbedQuantile
#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.canonical_is_source_perturbed_quantile
#print axioms Papers.GeneralFunctional.PositiveQuantileDomainComponents.source_perturbation_arbitrary_quantiles



section LateF4QuantileChoice
set_option autoImplicit false
open MeasureTheory Set
namespace Papers.GeneralFunctional.LateF4ChoiceRepair

/-- For [the baseline and perturbation functions](hyp:p,deltaBar), [the amplitude and level](hyp:eta,q), [validity of the actual perturbed density](hyp:hperturbed), and [the interior level condition](hyp:hq), [the source-facing perturbed quantile is the existing lower generalized inverse](goal), with no extra numerical root input. -/
-- @node: def:alpha-invariant-perturbed-quantile
noncomputable def sourceCanonicalPerturbedQuantile
    (p deltaBar : ℝ → ℝ) (eta q : ℝ)
    (hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hq : q ∈ Ioo (0 : ℝ) 1) : ℝ :=
  Definitions.AlphaInvariantPerturbedQuantile p deltaBar eta q hperturbed hq

/-- For [a continuous integrand on the unit interval](hyp:hf), [its nonnegativity on that interval](hyp:hnonneg), [a root in the interval](hyp:hz), [strict positivity of the density at that root](hyp:hpos), and [its cumulative equation at the specified level](hyp:hroot), [every other cumulative root on the full unit interval equals it](goal). Strict positivity is needed only at the supplied root, not on the entire interval. -/
lemma cdf_root_unique_of_density_pos_at_root
    (f : ℝ → ℝ) (q z : ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hz : z ∈ Icc (0 : ℝ) 1) (hpos : 0 < f z)
    (hroot : (∫ x in (0 : ℝ)..z, f x) = q) :
    ∀ y ∈ Icc (0 : ℝ) 1, (∫ x in (0 : ℝ)..y, f x) = q → y = z := by
  intro y hy hyroot
  have hiZ : IntervalIntegrable f volume (0 : ℝ) z :=
    (hf.mono (Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_of_Icc hz.1
  have hiY : IntervalIntegrable f volume (0 : ℝ) y :=
    (hf.mono (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1
  rcases lt_trichotomy y z with hyz | hyz | hzy
  · have hZero : (∫ x in y..z, f x) = 0 := by
      have hDiff := intervalIntegral.integral_interval_sub_left hiZ hiY
      rw [hroot,hyroot,sub_self] at hDiff
      exact hDiff.symm
    have hPositive : 0 < ∫ x in y..z, f x :=
      intervalIntegral.integral_pos hyz (hf.mono (Icc_subset_Icc hy.1 hz.2))
        (fun x hx => hnonneg x ⟨hy.1.trans hx.1.le,hx.2.trans hz.2⟩)
        ⟨z,⟨hyz.le,le_rfl⟩,hpos⟩
    linarith
  · exact hyz
  · have hZero : (∫ x in z..y, f x) = 0 := by
      have hDiff := intervalIntegral.integral_interval_sub_left hiY hiZ
      rw [hyroot,hroot,sub_self] at hDiff
      exact hDiff.symm
    have hPositive : 0 < ∫ x in z..y, f x :=
      intervalIntegral.integral_pos hzy (hf.mono (Icc_subset_Icc hz.1 hy.2))
        (fun x hx => hnonneg x ⟨hz.1.trans hx.1.le,hx.2.trans hy.2⟩)
        ⟨z,⟨le_rfl,hzy.le⟩,hpos⟩
    linarith

/-- Use [the positive regular baseline density](hyp:hdensity), [the interior level](hyp:hq), [the matching interval](hyp:hinterval), [the matching extension with its source moments](hyp:hextension), [the valid perturbed density](hyp:hperturbed), [the root lies between the two matching endpoints](hyp:hlocation), and [its actual cumulative equation](hyp:hroot). [That root equals the existing canonical inverse quantile](goal), because the already proved source identity makes the perturbed density positive there. No amplitude restriction or new global perturbed-density floor is imposed. -/
lemma source_local_root_eq_canonical
    (p deltaBar : ℝ → ℝ) (eta q lp rl ru z : ℝ)
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru)
    (hextension : Assumptions.AlphaInvariantExtension p deltaBar
      (Definitions.UnivariateQuantile p q hdensity.1 hq) rl ru)
    (hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hlocation : z ∈ Icc rl ru)
    (hroot : (∫ x in (0 : ℝ)..z, p x + eta * deltaBar x) = q) :
    z = sourceCanonicalPerturbedQuantile p deltaBar eta q hperturbed hq := by
  let f := fun y => p y + eta * deltaBar y
  let a := Definitions.UnivariateQuantile p q hdensity.1 hq
  have hSub : Icc rl ru ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hinterval.1.le hinterval.2.2.2.le
  have ha01 : a ∈ Icc (0 : ℝ) 1 :=
    ⟨(hinterval.1.trans hinterval.2.1).le,(hinterval.2.2.1.trans hinterval.2.2.2).le⟩
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    hdensity.2.1.continuousOn.add (continuousOn_const.mul hextension.1.continuousOn)
  have hValue : f z = p a :=
    PositiveQuantileDomainComponents.invariant_at_any_local_root hdensity hq hinterval
      hextension z hlocation hroot
  have hpos : 0 < f z := hValue.symm ▸
    hdensity.2.2.1.trans_le (hdensity.2.2.2 a ha01)
  have hCanonical := PositiveQuantileDomainComponents.perturbed_quantile_level p deltaBar eta q
    hdensity.2.1.continuousOn hextension.1.continuousOn hperturbed hq
  have hUnique := cdf_root_unique_of_density_pos_at_root f q z hf
    hperturbed.2.1 (hSub hlocation) hpos hroot
  exact (hUnique _ ⟨hCanonical.1.1.le,hCanonical.1.2.le⟩ hCanonical.2).symm

-- keep: Currently unused compatibility/support certificate. Retain the equality certificate relating the historical local-root helper to the canonical quantile under their matching hypotheses; the broader old helper remains available as requested.
/-- Under [the exact positive baseline condition](hyp:hdensity), [interior level](hyp:hq), [matching interval and extension](hyp:hinterval,hextension), [valid actual perturbed density](hyp:hperturbed), [source-local root location](hyp:hlocation), and [root equation](hyp:hroot), [the historical arbitrary-root helper and the canonical source facade have exactly the same value](goal). The old helper remains available for its broader supporting scope. -/
lemma historical_local_root_value_eq_canonical
    (p deltaBar : ℝ → ℝ) (eta q lp rl ru z : ℝ)
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru)
    (hextension : Assumptions.AlphaInvariantExtension p deltaBar
      (Definitions.UnivariateQuantile p q hdensity.1 hq) rl ru)
    (hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hlocation : z ∈ Icc rl ru)
    (hroot : (∫ x in (0 : ℝ)..z, p x + eta * deltaBar x) = q) :
    PositiveQuantileDomainComponents.sourcePerturbedQuantile p deltaBar eta q z
      hperturbed hq (Icc_subset_Icc hinterval.1.le hinterval.2.2.2.le hlocation) hroot =
        sourceCanonicalPerturbedQuantile p deltaBar eta q hperturbed hq := by
  exact source_local_root_eq_canonical p deltaBar eta q lp rl ru z
    hdensity hq hinterval hextension hperturbed hlocation hroot

-- keep: Currently unused compatibility/support certificate. Retain this canonical-quantile source corollary, which exposes the existing complete invariance result at the same amplitude and interval; no direct current proof consumption is asserted.
/-- Use [the source positive regular baseline](hyp:hdensity), [interior level](hyp:hq), [matching interval](hyp:hinterval), [matching extension](hyp:hextension), [valid actual perturbed density](hyp:hperturbed), and [the canonical quantile's original matching-interval location](hyp:hlocation). [The source density-at-quantile conclusion holds at the canonical facade](goal), reusing the existing complete canonical proof with the same amplitude and interval. -/
lemma source_canonical_quantile_invariance
    (p deltaBar : ℝ → ℝ) (eta q lp rl ru : ℝ)
    (hdensity : Assumptions.AlphaInvariantDensity p lp)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hinterval : Assumptions.AlphaInvariantInterval rl
      (Definitions.UnivariateQuantile p q hdensity.1 hq) ru)
    (hextension : Assumptions.AlphaInvariantExtension p deltaBar
      (Definitions.UnivariateQuantile p q hdensity.1 hq) rl ru)
    (hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y))
    (hlocation : Assumptions.AlphaInvariantQuantileLocation
      (sourceCanonicalPerturbedQuantile p deltaBar eta q hperturbed hq) rl ru) :
    p (sourceCanonicalPerturbedQuantile p deltaBar eta q hperturbed hq) +
      eta * deltaBar (sourceCanonicalPerturbedQuantile p deltaBar eta q hperturbed hq) =
        p (Definitions.UnivariateQuantile p q hdensity.1 hq) := by
  exact AlphaInvariantPerturbation (p := p) (deltaBar := deltaBar) (q := q)
    (lp := lp) (eta := eta) (rl := rl) (ru := ru)
    hdensity hq hinterval hextension hperturbed hlocation

end Papers.GeneralFunctional.LateF4ChoiceRepair
end LateF4QuantileChoice
