module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Proved marginal and coupling identities

These independent components discharge the algebraic and measure-theoretic
content of the paper's no-shift coupling remark. No scaffolded theorem is used.
-/

public section

open MeasureTheory

namespace Papers.GeneralFunctional.NoShiftComponents

/-- [The first-coordinate pushforward of an integrable signed density has density given by integrating out the second coordinate](goal). Use [the two measurable spaces](hyp:Z,W), [sigma-finite reference measures](hyp:μ,ν), and [an integrable real function](hyp:g,hg). -/
lemma density_marginal {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) (ν : Measure W) [SigmaFinite μ] [SigmaFinite ν]
    (g : Z × W → ℝ) (hg : Integrable g (μ.prod ν)) :
    ((μ.prod ν).withDensityᵥ g).map Prod.fst =
      μ.withDensityᵥ (fun z => ∫ w, g (z, w) ∂ν) := by
  ext1 s hs
  rw [VectorMeasure.map_apply _ measurable_fst hs,
    withDensityᵥ_apply hg (measurable_fst hs),
    withDensityᵥ_apply hg.integral_prod_left hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set W) := by
    ext x
    simp
  rw [hpre]
  simpa using setIntegral_prod g (s := s) (t := Set.univ) hg.integrableOn

/-- [Bounded modulation in the retained first coordinate commutes with signed-density marginalization](goal). Use [the three measurable spaces](hyp:Z₁,Z₂,W), [their sigma-finite references](hyp:μ₁,μ₂,ν), [an integrable joint signed density](hyp:g,hg), [a measurable modulation function](hyp:ψ,hψ), and [its uniform absolute bound](hyp:C,hbound). Zero modulation is included. -/
lemma marginal_modulation_commutes {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (ν : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν]
    (g : (Z₁ × Z₂) × W → ℝ) (hg : Integrable g ((μ₁.prod μ₂).prod ν))
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C) :
    (((μ₁.prod μ₂).prod ν).withDensityᵥ
      (fun o => ψ o.1.1 * g o)).map Prod.fst =
    (μ₁.prod μ₂).withDensityᵥ
      (fun z => ψ z.1 * ∫ w, g (z, w) ∂ν) := by
  have hmod : Integrable (fun o => ψ o.1.1 * g o) ((μ₁.prod μ₂).prod ν) := by
    apply hg.bdd_mul (c := C) ((hψ.comp measurable_fst).comp measurable_fst).aestronglyMeasurable
    apply ae_of_all
    intro o
    simpa only [Real.norm_eq_abs, Function.comp_apply] using hbound o.1.1
  rw [density_marginal (μ₁.prod μ₂) ν _ hmod]
  congr 1
  funext z
  exact integral_const_mul (ψ z.1) (fun w => g (z, w))

/-- [Marginalizing an affine signed-density path gives the affine path of the integrated densities](goal). Use [the two measurable spaces](hyp:Z,W), [their sigma-finite references](hyp:μ,ν), [the integrable anchor and direction functions](hyp:p,g,hp,hg), and [any real path parameter](hyp:t). -/
lemma affine_density_path_marginal {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) (ν : Measure W) [SigmaFinite μ] [SigmaFinite ν]
    (p g : Z × W → ℝ) (hp : Integrable p (μ.prod ν))
    (hg : Integrable g (μ.prod ν)) (t : ℝ) :
    (((μ.prod ν).withDensityᵥ p) + t • ((μ.prod ν).withDensityᵥ g)).map Prod.fst =
    μ.withDensityᵥ (fun z => ∫ w, p (z, w) ∂ν) +
      t • μ.withDensityᵥ (fun z => ∫ w, g (z, w) ∂ν) := by
  rw [VectorMeasure.map_add, VectorMeasure.map_smul,
    density_marginal μ ν p hp, density_marginal μ ν g hg]

/-- [The target direction is the mapped training direction](goal) when [the mapped base measures agree](hyp:hbase) and [the affine paths agree at a nonzero parameter](hyp:t,ht,hpath). Use [the two measurable spaces](hyp:A,B), [the base and direction vector measures](hyp:P,G,Q,K), and [the coordinate map](hyp:f). -/
lemma coupled_direction_eq_of_nonzero_step {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (P G : VectorMeasure A ℝ) (Q K : VectorMeasure B ℝ) (f : A → B)
    (t : ℝ) (ht : t ≠ 0) (hbase : P.map f = Q)
    (hpath : (P + t • G).map f = Q + t • K) : G.map f = K := by
  rw [VectorMeasure.map_add, VectorMeasure.map_smul, hbase] at hpath
  have hs : t • G.map f = t • K := add_left_cancel hpath
  have hinv := congrArg (fun V : VectorMeasure B ℝ => t⁻¹ • V) hs
  simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using hinv

-- keep: Currently unused saved-checkpoint/API compatibility endpoint coupled_affine_direction_iff in NoShiftComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Affine coupling throughout a positive two-sided interval is equivalent to equality of the target and mapped training directions](goal). Use [the two measurable spaces](hyp:A,B), [the base and direction vector measures](hyp:P,G,Q,K), [the coordinate map](hyp:f), [a positive interval radius](hyp:r,hr), and [coupling of the base measures](hyp:hbase). -/
theorem coupled_affine_direction_iff {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (P G : VectorMeasure A ℝ) (Q K : VectorMeasure B ℝ) (f : A → B)
    (r : ℝ) (hr : 0 < r) (hbase : P.map f = Q) :
    (∀ t : ℝ, |t| ≤ r → (P + t • G).map f = Q + t • K) ↔ G.map f = K := by
  constructor
  · intro h
    apply coupled_direction_eq_of_nonzero_step P G Q K f r hr.ne' hbase
    exact h r (by rw [abs_of_pos hr])
  · intro h t _
    rw [VectorMeasure.map_add, VectorMeasure.map_smul, hbase, h]

end Papers.GeneralFunctional.NoShiftComponents
