module
public import Papers.CateLrNov22.Prior.Helpers.GenericMercerCoordinates

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
/-- If [every RKHS function is square-integrable under the probability design
law](hyp:hfinite), [the inclusion into population L2 is injective](hyp:hembed),
and [the square root of the kernel diagonal is everywhere at most
kappa](hyp:hdiag), [there exists an ordered Mercer system of eigenvalues and
RKHS representatives](goal). -/
lemma genericMercer_exists (PX : Measure X) [IsProbabilityMeasure PX] (kappa : ℝ)
    (hfinite : ∀ f : H, MemLp (fun x => f x) 2 PX)
    (hembed : Function.Injective (kernelL2 (H := H) PX))
    (hdiag : ∀ x, Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) ≤ kappa) :
    ∃ data : (ℕ → ℝ) × (ℕ → H), orderedMercer PX data := by
  classical
  obtain ⟨I, lam, e, hpos, hw, horth, heigen, hexpand, hpopulation, henergy⟩ :=
    GenericMercer.spectral_data PX hfinite kappa hembed hdiag
  let w := lam
  let v := PositiveSpectralOrdering.orderedValue w hw
  let g := PositiveSpectralOrdering.reindex w hw e
  have hzero : kernelL2 PX (0 : H) = 0 := by
    rw [← GenericMercer.inclusionLinear_eq PX hfinite]
    exact map_zero (GenericMercer.inclusionLinear PX hfinite)
  have he0 (i : I) : e i ≠ 0 := by
    intro hi
    have hn := horth.norm_eq_one i
    rw [hi, hzero, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨(v, g), PositiveSpectralOrdering.orderedValue_nonneg w hw,
    PositiveSpectralOrdering.orderedValue_antitone w hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs]
    | some i =>
      simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, (hpos i).ne', he0 i, w]
  · have havail (j : {j : ℕ // 0 < v j}) :
        ∃ i, PositiveSpectralOrdering.selected w hw j.1 = some i := by
      cases hs : PositiveSpectralOrdering.selected w hw j.1 with
      | none =>
        have hj := j.2
        simp [v, PositiveSpectralOrdering.orderedValue, hs] at hj
      | some i => exact ⟨i, rfl⟩
    choose label hlabel using havail
    have hembed : Function.Injective label := by
      intro a b hab
      apply Subtype.ext
      exact PositiveSpectralOrdering.selected_injective w hw (hlabel a)
        (by rw [hab]; exact hlabel b)
    have hg (j : {j : ℕ // 0 < v j}) : kernelL2 PX (g j.1) =
        kernelL2 PX (e (label j)) := by
      change kernelL2 PX (PositiveSpectralOrdering.reindex w hw e j.1) = _
      rw [PositiveSpectralOrdering.reindex, hlabel j]
    simpa only [hg, Function.comp_def] using horth.comp label hembed
  · intro j x
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none =>
      simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, hzero, integralKernel]
    | some i =>
      change integralKernel PX (kernelL2 PX (g j)) x = v j * g j x
      rw [show g j = e i from by simp [g, PositiveSpectralOrdering.reindex, hs],
        show v j = lam i from by simp [v, PositiveSpectralOrdering.orderedValue, hs, w]]
      exact heigen i x
  · intro f
    have hh := PositiveSpectralOrdering.hasSum_reindex w hw
      (hexpand f)
      (fun i _ => hpos i)
    apply hh.congr_fun
    intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [g, PositiveSpectralOrdering.reindex, hs, hzero]
    | some i => simp [g, PositiveSpectralOrdering.reindex, hs]
  · intro f
    have hh := PositiveSpectralOrdering.hasSum_reindex w hw
      (hpopulation f)
      (fun i _ => hpos i)
    symm
    apply HasSum.tsum_eq
    apply hh.congr_fun
    intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [g, PositiveSpectralOrdering.reindex, hs, hzero]
    | some i => simp [g, PositiveSpectralOrdering.reindex, hs]
  · intro f
    have hh := PositiveSpectralOrdering.hasSum_reindex w hw
      (henergy f)
      (fun i _ => hpos i)
    symm
    apply HasSum.tsum_eq
    apply hh.congr_fun
    intro j
    cases hs : PositiveSpectralOrdering.selected w hw j with
    | none => simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, hzero]
    | some i => simp [v, g, PositiveSpectralOrdering.orderedValue,
        PositiveSpectralOrdering.reindex, hs, w]

/-- For [a probability design law](hyp:PX) and [a kernel bound kappa](hyp:kappa),
given [square-integrability of every RKHS function](hyp:hfinite),
[injectivity of the population L2 inclusion](hyp:hembed), and [the bound kappa
on the square root of the kernel diagonal](hyp:hdiag), [the selected Mercer
data](goal) are one ordered Mercer system of eigenvalues and RKHS representatives. -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
def genericMercer (PX : Measure X) [IsProbabilityMeasure PX] (kappa : ℝ)
    (hfinite : ∀ f : H, MemLp (fun x => f x) 2 PX)
    (hembed : Function.Injective (kernelL2 (H := H) PX))
    (hdiag : ∀ x, Real.sqrt (StatLean.NonparametricStatistics.scalarKernel H x x) ≤ kappa) :
    (ℕ → ℝ) × (ℕ → H) := Classical.choose (genericMercer_exists PX kappa hfinite hembed hdiag)

end
end Papers.CateLrNov22.Prior
