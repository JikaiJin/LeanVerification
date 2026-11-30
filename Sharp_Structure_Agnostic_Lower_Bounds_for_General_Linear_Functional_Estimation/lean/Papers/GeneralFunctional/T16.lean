module

public import Papers.GeneralFunctional.Helpers.Readings
public import Papers.GeneralFunctional.ZeroSampleComponents
public import Papers.GeneralFunctional.HypercubeHellingerComponents
public import Papers.GeneralFunctional.DensityTransportComponents

/-!
# Multi-sample hypercube-mixture Hellinger bound

Source: `sections/appendix/sec_fuzzy.tex:27–87`. Zero sample sizes are
permitted. Coordinate priors are arbitrary probability laws. The extended
inequality preserves the zero-sample and infinite-divergence conventions;
on the finite branch it is the paper's real-valued displayed bound.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

-- @env: S5
variable {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]

-- @node: thm:semi-param-thm
/-- For [sigma-finite reference measures](hyp:μ), [baseline population laws](hyp:P), [coordinate-indexed alternative laws](hyp:Q), [independent coordinate priors](hyp:π), [baseline density versions](hyp:p), [alternative density versions](hyp:q), and [population cell families](hyp:B), with [at least one population](hyp:hS) and [at least one cell](hyp:hm), [baseline densities](hyp:hP) and [alternative densities](hyp:hQ) define the independent experiments. A [common measurable partition](hyp:hpartition), [unchanged cell probabilities](hyp:hcell), [one-coordinate dependence within each cell](hyp:hlocal), [prior centering](hyp:hcenter), and [jointly measurable alternative densities](hyp:hjoint), together with [the extended chi-square convention at zero density](hyp:hreading19) and [the same convention at its second binding](hyp:hreading25), give [the squared Hellinger bound for the full joint mixture experiments](goal) under [the occupancy bound](hyp:hoccupancy). The bound is exp(A)/2 times the total sample count squared, the maximal baseline cell probability and the squared normalized within-cell divergence. Individual population sample sizes may be zero. -/
theorem SemiParamThm
    (μ : ∀ s, Measure (Ω s)) [∀ s, SigmaFinite (μ s)]
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (π : ∀ j, ProbabilityMeasure (Λ j))
    (p : ∀ s, Ω s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ω s → ℝ)
    (B : ∀ s, Fin m → Set (Ω s)) (n : Fin S → ℕ) (A : ℝ)
    (hS : 0 < S) (hm : 0 < m)
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hlocal : Assumptions.HypercubeCoordinateLocality q B)
    (hcenter : Assumptions.HypercubeCentering μ p q π)
    (hjoint : Assumptions.Bk6 q)
    (hreading19 : Assumptions.Pin19) (hreading25 : Assumptions.Pin25)
    (hoccupancy : Assumptions.HypercubeOccupancy
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.2
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 A) :
    ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      (Definitions.HypercubeJointLaws P Q π n).1
      (Definitions.HypercubeJointLaws P Q π n).2.2) ≤
    ENNReal.ofReal (Real.exp A / 2) *
      ((Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.2 : ℝ≥0∞) ^ 2 *
      ENNReal.ofReal (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 *
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ^ 2 := by
  by_cases hz : n = fun _ => 0
  · subst n
    rw [ZeroSampleComponents.hypercube_hellinger_zero]
    simp
  · have _ := hreading19
    have _ := hreading25
    have hN : 0 < ∑ s, n s := by
      by_contra hn
      have hsum : (∑ s, n s) = 0 := Nat.eq_zero_of_not_pos hn
      apply hz
      funext s
      exact (Finset.sum_eq_zero_iff.mp hsum) s (Finset.mem_univ s)
    have hpmax : 0 < (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 :=
      ((hcell ⟨0, hS⟩ ⟨0, hm⟩).1).trans_le
        ((HypercubeMGFComponents.source_cell_mass_bounds μ P Q p q B n hS hm hcell).2 _ _)
    have hb := ZeroSampleComponents.divergence_ne_top_of_positive_occupancy
      _ hN _ _ hpmax _ hoccupancy
    have hH := HypercubeHellingerComponents.actual_hypercube_hellinger_finite
      μ P Q π p q B n hS hm hP hQ hpartition hcell hjoint hlocal hcenter hb
    exact HypercubeHellingerComponents.finite_ennreal_hellinger_bound
      _ (∑ s, n s) _ A _ hpmax.le hoccupancy.1.le hb
      (by simpa only [Nat.cast_sum] using hH)

/-- Assume [the function `Q` with type `(∀ j, Λ j) → ProbabilityMeasure X`](hyp:Q), and [the indexed family `π : ∀ j, ProbabilityMeasure (Λ j)`](hyp:π), and [the function `q` with type `(∀ j, Λ j) → X → ℝ`](hyp:q), and [positivity `0 < m`](hyp:hm), and [a nonnegative measurable density representing the probability law (`DensityRepresentative μ P p`)](hyp:hP), and [the family of probability density representations `∀ a, DensityRepresentative μ (Q a) (q a)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition (S := 1) (fun _ => B)`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities (S := 1) (fun _ => P) (fun a _ => Q a) (fun _ => B)`)](hyp:hcell), and [the identity `Assumptions.HypercubeCoordinateLocality (S := 1) (fun a _ => q a) (fun _ => B)`](hyp:hlocal), and [the identity `Assumptions.HypercubeCentering (S := 1) (fun _ => μ) (fun _ => p) (fun a _ => q a) π`](hyp:hcenter), and [the identity `Assumptions.Bk6 (S := 1) (fun a _ => q a)`](hyp:hjoint), and [the extended chi-square integrand zero at two zero densities, infinite at zero base and positive alternative, and equal to the ordinary squared density difference divided by the positive base otherwise (`Assumptions.Pin19`)](hyp:hreading19), and [the extended chi-square integrand zero at two zero densities, infinite at zero base and positive alternative, and equal to the ordinary squared density difference divided by the positive base otherwise (`Assumptions.Pin25`)](hyp:hreading25), and [the identity `Assumptions.HypercubeOccupancy n (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P) (fun a _ => Q a) (fun _ => p) (fun a _ => q a) (fun _ => B) (fun _ => n) (Nat.zero_lt_succ 0) hm).2.1 (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P) (fun a _ => Q a) (fun _ => p) (fun a _ => q a) (fun _ => B) (fun _ => n) (Nat.zero_lt_succ 0) hm).1 A`](hyp:hoccupancy). Then [For the ordinary n-observation IID base law and the mixture of IID alternative laws under the product of the supplied coordinate priors, the extended nonnegative value of the squared Hellinger distance is at most ofReal(exp(A)/2) times n², times ofReal of the source cell-mass cap, times the square of the source extended divergence size. This includes n=0 and arbitrary coordinate priors](goal).

The conclusion in notation is `ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi fun x => ↑P) ((Measure.pi fun j => ↑(π j)).bind fun a => Measure.pi fun x => ↑(Q a))) ≤ ENNReal.ofReal (Real.exp A / 2) * ↑n ^ 2 * ENNReal.ofReal (Definitions.HypercubeSizeParameters (fun x => μ) (fun x => P) (fun a x => Q a) (fun x => p) (fun a x => q a) (fun x => B) (fun x => n) ⋯ hm).2.1 * (Definitions.HypercubeSizeParameters (fun x => μ) (fun x => P) (fun a x => Q a) (fun x => p) (fun a x => q a) (fun x => B) (fun x => n) ⋯ hm).1 ^ 2`.

`rem:hellinger-multisample`, `sections/appendix/sec_fuzzy.tex:424–432`. -/
lemma hellinger_single_sample_specialization
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (P : ProbabilityMeasure X) (Q : (∀ j, Λ j) → ProbabilityMeasure X)
    (π : ∀ j, ProbabilityMeasure (Λ j))
    (p : X → ℝ) (q : (∀ j, Λ j) → X → ℝ)
    (B : Fin m → Set X) (n : ℕ) (A : ℝ) (hm : 0 < m)
    (hP : DensityRepresentative μ P p)
    (hQ : ∀ a, DensityRepresentative μ (Q a) (q a))
    (hpartition : Assumptions.HypercubePartition (S := 1) (fun _ => B))
    (hcell : Assumptions.HypercubeCellProbabilities
      (S := 1) (fun _ => P) (fun a _ => Q a) (fun _ => B))
    (hlocal : Assumptions.HypercubeCoordinateLocality
      (S := 1) (fun a _ => q a) (fun _ => B))
    (hcenter : Assumptions.HypercubeCentering
      (S := 1) (fun _ => μ) (fun _ => p) (fun a _ => q a) π)
    (hjoint : Assumptions.Bk6 (S := 1) (fun a _ => q a))
    (hreading19 : Assumptions.Pin19) (hreading25 : Assumptions.Pin25)
    (hoccupancy : Assumptions.HypercubeOccupancy n
      (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ)
        (fun _ => P) (fun a _ => Q a) (fun _ => p) (fun a _ => q a)
        (fun _ => B) (fun _ => n) (Nat.zero_lt_succ 0) hm).2.1
      (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ)
        (fun _ => P) (fun a _ => Q a) (fun _ => p) (fun a _ => q a)
        (fun _ => B) (fun _ => n) (Nat.zero_lt_succ 0) hm).1 A) :
    ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (P : Measure X)))
      ((Measure.pi (fun j => (π j : Measure (Λ j)))).bind
        (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure X))))) ≤
    ENNReal.ofReal (Real.exp A / 2) * (n : ℝ≥0∞) ^ 2 *
      ENNReal.ofReal
        (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ)
          (fun _ => P) (fun a _ => Q a) (fun _ => p) (fun a _ => q a)
          (fun _ => B) (fun _ => n) (Nat.zero_lt_succ 0) hm).2.1 *
      (Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ)
        (fun _ => P) (fun a _ => Q a) (fun _ => p) (fun a _ => q a)
        (fun _ => B) (fun _ => n) (Nat.zero_lt_succ 0) hm).1 ^ 2 := by
  classical
  by_cases hn : n = 0
  · subst n
    have hq : (fun a => Measure.pi (fun _ : Fin 0 => (Q a : Measure X))) =
        (fun _ : ∀ j, Λ j => Measure.pi (fun _ : Fin 0 => (P : Measure X))) := by
      funext a
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [hq, Measure.bind_const]
    simp [Causalean.Stat.Minimax.hellingerSqMeasure, Causalean.Stat.hellingerSqDensity]
  · let μs : Fin 1 → Measure X := fun _ => μ
    let Ps : Fin 1 → ProbabilityMeasure X := fun _ => P
    let Qs : (∀ j, Λ j) → Fin 1 → ProbabilityMeasure X := fun a _ => Q a
    let ps : Fin 1 → X → ℝ := fun _ => p
    let qs : (∀ j, Λ j) → Fin 1 → X → ℝ := fun a _ => q a
    let Bs : Fin 1 → Fin m → Set X := fun _ => B
    let ns : Fin 1 → ℕ := fun _ => n
    have hpmax : 0 < (Definitions.HypercubeSizeParameters μs Ps Qs ps qs Bs ns
        (Nat.zero_lt_succ 0) hm).2.1 :=
      ((hcell 0 ⟨0, hm⟩).1).trans_le
        ((HypercubeMGFComponents.source_cell_mass_bounds μs Ps Qs ps qs Bs ns
          (Nat.zero_lt_succ 0) hm hcell).2 0 ⟨0, hm⟩)
    have hb := ZeroSampleComponents.divergence_ne_top_of_positive_occupancy
      n (Nat.pos_of_ne_zero hn) _ A hpmax _ hoccupancy
    have hdata := HypercubeDivergenceComponents.likelihood_density
      μs Ps Qs ps qs Bs ns (Nat.zero_lt_succ 0) hm
      (fun _ => hP) (fun a _ => hQ a) hpartition hcell hb
    let ρ : ProbabilityMeasure (∀ j, Λ j) :=
      ⟨Measure.pi (fun j => (π j : Measure (Λ j))), by infer_instance⟩
    let Pn : ProbabilityMeasure (Fin n → X) :=
      ⟨Measure.pi (fun _ : Fin n => (P : Measure X)), by infer_instance⟩
    let P₀ : ProbabilityMeasure (Fin 1 → Fin n → X) :=
      ⟨Measure.pi (fun _ : Fin 1 => (Pn : Measure (Fin n → X))), by infer_instance⟩
    let r : (∀ j, Λ j) → (Fin n → X) → ℝ := fun a x => ∏ i, q a (x i) / p (x i)
    let M : (Fin n → X) → ℝ≥0∞ := fun x => ∫⁻ a, ENNReal.ofReal (r a x) ∂(ρ : Measure _)
    have hr : Measurable (Function.uncurry r) := by
      apply Finset.measurable_prod
      intro i _
      exact ((hjoint 0).div (hP.1.comp measurable_snd)).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hr0 (a : ∀ j, Λ j) (x : Fin n → X) : 0 ≤ r a x :=
      Finset.prod_nonneg fun i _ => div_nonneg ((hQ a).2.1 (x i)) (hP.2.1 (x i))
    have hmean (a : ∀ j, Λ j) : (∫ x, r a x ∂(Pn : Measure _)) = 1 := by
      change (∫ x : Fin n → X, ∏ i, q a (x i) / p (x i)
        ∂Measure.pi (fun _ : Fin n => (P : Measure X))) = 1
      rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun z : X => q a z / p z)]
      have hunit : (∫ z, q a z / p z ∂(P : Measure X)) = 1 := (hdata a 0).2.2.2.1
      simp only [hunit, Finset.prod_const_one]
    have hM : Measurable M := hr.ennreal_ofReal.lintegral_prod_left'
      (μ := (ρ : Measure _))
    have hmass := MixtureLikelihoodMomentComponents.mixture_density_mass_one
      ρ Pn r hr hr0 hmean
    have he : MeasurePreserving (fun x : Fin 1 → Fin n → X => x 0)
        (P₀ : Measure _) (Pn : Measure _) := measurePreserving_eval _ 0
    have hmass₀ : (∫⁻ x : Fin 1 → Fin n → X, M (x 0) ∂(P₀ : Measure _)) = 1 :=
      (he.lintegral_comp hM).trans hmass
    have hrep (a : ∀ j, Λ j) : Measure.pi (fun _ : Fin n => (Q a : Measure X)) =
        (Pn : Measure _).withDensity (fun x => ENNReal.ofReal (r a x)) :=
      ProductLikelihoodComponents.product_likelihood_density
        (fun _ : Fin n => P) (fun _ => Q a) (fun _ => fun z => q a z / p z)
        (fun _ => (hdata a 0).1) (fun _ => (hdata a 0).2.1)
        (fun _ => (hdata a 0).2.2.2.2)
    have hmixture : (ρ : Measure _).bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure X))) =
        (Pn : Measure _).withDensity M := by
      have heq : (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure X))) =
          (fun a => (Pn : Measure (Fin n → X)).withDensity
            (fun x => ENNReal.ofReal (r a x))) := funext hrep
      rw [heq]
      exact MixtureDensityComponents.mixture_withDensity_eq
        (ρ : Measure (∀ j, Λ j)) (Pn : Measure (Fin n → X))
        (fun a x => ENNReal.ofReal (r a x)) hr.ennreal_ofReal
    have hrep₀ := HypercubeDivergenceComponents.joint_mixture_density
      μs Ps Qs ps qs Bs ns (Nat.zero_lt_succ 0) hm π
      (fun _ => hP) (fun a _ => hQ a) hpartition hcell hjoint hb
    have hmixture₀ : (Definitions.HypercubeJointLaws Ps Qs π ns).2.2 =
        (P₀ : Measure _).withDensity (fun x => M (x 0)) := by
      simpa only [Definitions.HypercubeJointLaws, independentSamples, Ps, Qs, ns, qs, ps,
        ρ, P₀, Pn, M, r, ProbabilityMeasure.coe_mk, Fin.prod_univ_one] using hrep₀
    have htransport := DensityTransportComponents.hellinger_withDensity_transport
      P₀ Pn (fun x : Fin 1 → Fin n → X => x 0) he M hM hmass₀ hmass
    have hocc : Assumptions.HypercubeOccupancy
        (Definitions.HypercubeSizeParameters μs Ps Qs ps qs Bs ns (Nat.zero_lt_succ 0) hm).2.2
        (Definitions.HypercubeSizeParameters μs Ps Qs ps qs Bs ns (Nat.zero_lt_succ 0) hm).2.1
        (Definitions.HypercubeSizeParameters μs Ps Qs ps qs Bs ns (Nat.zero_lt_succ 0) hm).1 A := by
      simpa only [Definitions.HypercubeSizeParameters, Fin.sum_univ_one] using hoccupancy
    have hbound := SemiParamThm μs Ps Qs π ps qs Bs ns A
      (Nat.zero_lt_succ 0) hm (fun _ => hP) (fun a _ => hQ a)
      hpartition hcell hlocal hcenter hjoint hreading19 hreading25 hocc
    rw [hmixture₀] at hbound
    change ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      (P₀ : Measure _) ((P₀ : Measure (Fin 1 → Fin n → X)).withDensity
        (fun x : Fin 1 → Fin n → X => M (x 0)))) ≤ _ at hbound
    rw [htransport] at hbound
    rw [← hmixture] at hbound
    simpa only [Definitions.HypercubeSizeParameters, Fin.sum_univ_one,
      μs, Ps, Qs, ps, qs, Bs, ns, Pn, ρ, ProbabilityMeasure.coe_mk] using hbound


end Papers.GeneralFunctional
