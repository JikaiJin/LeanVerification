module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitMaster
public import Papers.CateLrNov22.Prior.Helpers.ObservationConsequences
public import Papers.CateLrNov22.Prior.Helpers.RKHSLearners
public import Papers.CateLrNov22.Prior.Helpers.CriticalRadiusBounds
public import Papers.CateLrNov22.Prior.T20
public import Papers.CateLrNov22.Prior.Helpers.UpperProductBounds
public import Papers.CateLrNov22.Prior.Helpers.UpperRateAlgebra
public import Papers.CateLrNov22.Prior.Helpers.UpperInteractionBounds
public import Papers.CateLrNov22.Prior.Helpers.UpperAssembly

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r)
[at least two](hyp:hr), [a positive RKHS radius](hyp:hR), and
[at least one fold](hyp:hL), assume [the separable continuous-kernel RKHS setup
with bounded kernel diagonal](hyp:hk) and [either polynomial capacity and sup-norm
interpolation with the exact polynomial scales, or the Gaussian assumptions with
the exact Gaussian scales](hyp:hcase). Then [for sufficiently large samples, every
balanced-fold doubly robust RKHS loss minimizer under the observation and nuisance
conditions estimates the projected CATE within a constant times the sum of the
sampling scale, square-root logarithmic confidence term, and nuisance scale, with
probability at least one minus the estimation and nuisance failure probabilities](goal). -/
lemma lr_rkhs_upper_canonical (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R kappa co MY : ℝ)
    (hR : 0 < R) (L : ℕ) (hL : 1 ≤ L) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : canonicalUpperCase (mercer_system (cubeMeasure d) eigen) r R p CLambda CInfinity sigma sc) :
    upperGuarantee r R kappa co MY hR L hk sc := by
  classical
  have hsc : sc = polynomialScales r R p ∨ sc = gaussianScales r R d :=
    hcase.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2)
  have hsnonneg := upper_sampling_nonneg r R p d sc hsc hR.le
  have hnnonneg : ∀ eg em, 0 ≤ eg → 0 ≤ em → 0 ≤ sc.2 eg em := by
    intro eg em heg hem
    rcases hcase with ⟨hcap,hi,rfl⟩ | ⟨hg,rfl⟩
    · exact sourcePolynomialNuisance_nonneg r eg em hr heg hem R p hR hcap.1 hcap.2.1
    · exact sourceGaussianNuisance_nonneg r eg em hr heg hem R hR d
  by_cases hnonzero : ∃ h : H, h ≠ 0
  · rcases hcase with ⟨hcap,hi,rfl⟩ | ⟨hg,rfl⟩
    · have hCI : 0 < CInfinity := hi.1
      let alpha := 4/truncatedExponent r-1
      have ha := upper_alpha_range r hr
      let B := fun t : ℝ => CInfinity*(2*R)^p*t^(1-p)
      apply upperGuarantee_of_interpolation hd r hr R kappa co MY hR L hL hk eigen
        (polynomialScales r R p) B
        (fun t ht => by dsimp [B]; positivity)
        (upper_polynomial_supremum kappa R p CInfinity hk hR.le hcap.1.le hcap.2.1.le hi)
        (upper_sampling_nonneg r R p d _ (Or.inl rfl) hR.le)
        (fun eg em heg hem => sourcePolynomialNuisance_nonneg r eg em hr heg hem R p hR hcap.1 hcap.2.1)
      · intro C0 hC0
        obtain ⟨D,hD,n0,hbound⟩ := critical_radii_polynomial R C0 kappa p CLambda
          hR hC0 L hL hk eigen hnonzero hcap
        refine ⟨D,hD,n0,?_⟩
        intro n hn hn1 delta hdelt hdelt1
        simpa only [upper_sampling_square_polynomial r hR.le hcap.1.le n] using
          hbound n hn hn1 delta hdelt hdelt1
      · intro C hC
        let D := max C (C*(CInfinity^alpha*2^(p*alpha)))
        have hD : 0 ≤ D := hC.trans (le_max_left _ _)
        obtain ⟨K,hK,habs⟩ := upper_polynomial_nuisance_absorption r hr R p D hR hcap.1.le hD
        refine ⟨K,hK,?_⟩
        intro t A eg em ht hA heg hem hcapbound hinterp
        apply habs t A eg em ht hA heg hem
        · apply hcapbound.trans
          have hh : 0 ≤ min eg em*(max eg em)^(truncatedExponent r/2-1)*t := by positivity
          have hh' := mul_le_mul_of_nonneg_right (le_max_left C (C*(CInfinity^alpha*2^(p*alpha)))) hh
          nlinarith only [hh']
        · have heq := upper_polynomial_interpolation_algebra hR.le hcap.1.le hcap.2.1.le hi.1.le ha.1 ha.2 ht
          change (CInfinity*(2*R)^p*t^(1-p))^alpha*t^(1-alpha) = _ at heq
          change t^2 ≤ A^2+C*(eg*em)*(B t)^alpha*t^(1-alpha) at hinterp
          have hrewrite : C*(eg*em)*(B t)^alpha*t^(1-alpha) =
              (C*(CInfinity^alpha*2^(p*alpha)))*(eg*em)*R^(p*alpha)*t^(1-p*alpha) := by
            dsimp only [B]
            calc
              _ = (C*(eg*em))*((CInfinity*(2*R)^p*t^(1-p))^alpha*t^(1-alpha)) := by ring
              _ = _ := by rw [heq]; ring
          rw [hrewrite] at hinterp
          apply hinterp.trans
          have hh : 0 ≤ (eg*em)*R^(p*alpha)*t^(1-p*alpha) := by positivity
          have hh' := mul_le_mul_of_nonneg_right (le_max_right C (C*(CInfinity^alpha*2^(p*alpha)))) hh
          change A^2+(C*(CInfinity^alpha*2^(p*alpha)))*(eg*em)*R^(p*alpha)*t^(1-p*alpha) ≤
            A^2+D*(eg*em)*R^(p*alpha)*t^(1-p*alpha)
          dsimp only [D]
          nlinarith only [hh']
    · obtain ⟨D,hD,hsup⟩ := upper_gaussian_supremum hd kappa R sigma hk hR hg
      let alpha := 4/truncatedExponent r-1
      have ha := upper_alpha_range r hr
      let B := fun t : ℝ => D*t*gauss_scale (R/t)^(d : ℝ)
      apply upperGuarantee_of_interpolation hd r hr R kappa co MY hR L hL hk eigen
        (gaussianScales r R d) B
        (fun t ht => by
          exact mul_nonneg (mul_nonneg hD.le ht)
            (Real.rpow_nonneg (gauss_scale_pos _ (div_nonneg hR.le ht)).le _))
        hsup
        (upper_sampling_nonneg r R p d _ (Or.inr rfl) hR.le)
        (fun eg em heg hem => sourceGaussianNuisance_nonneg r eg em hr heg hem R hR d)
      · intro C0 hC0
        obtain ⟨E,hE,n0,hbound⟩ := critical_radii_gaussian hd R C0 kappa sigma
          hR hC0 L hL hk eigen hnonzero hg
        refine ⟨E,hE,n0,?_⟩
        intro n hn hn1 delta hdelt hdelt1
        simpa only [upper_sampling_square_gaussian r hR.le n d hn1] using
          hbound n hn hn1 delta hdelt hdelt1
      · intro C hC
        let E := max C (C*D^alpha)
        have hE : 0 ≤ E := hC.trans (le_max_left _ _)
        obtain ⟨K,hK,habs⟩ := upper_gaussian_nuisance_absorption r hr R E d hR.le hE
        refine ⟨K,hK,?_⟩
        intro t A eg em ht hA heg hem hcapbound hinterp
        apply habs t A eg em ht hA heg hem
        · apply hcapbound.trans
          have hh : 0 ≤ min eg em*(max eg em)^(truncatedExponent r/2-1)*t := by positivity
          have hh' := mul_le_mul_of_nonneg_right (le_max_left C (C*D^alpha)) hh
          nlinarith only [hh']
        · have heq := upper_gaussian_interpolation_algebra d hD.le ht
            (gauss_scale_pos _ (div_nonneg hR.le ht)).le ha.1 ha.2
          change t^2 ≤ A^2+C*(eg*em)*(B t)^alpha*t^(1-alpha) at hinterp
          have hrewrite : C*(eg*em)*(B t)^alpha*t^(1-alpha) =
              (C*D^alpha)*(eg*em)*t*gauss_scale (R/t)^((d : ℝ)*alpha) := by
            dsimp only [B]
            calc
              _ = (C*(eg*em))*((D*t*gauss_scale (R/t)^(d : ℝ))^alpha*t^(1-alpha)) := by ring
              _ = _ := by rw [heq]; ring
          rw [hrewrite] at hinterp
          apply hinterp.trans
          have hh : 0 ≤ (eg*em)*t*gauss_scale (R/t)^((d : ℝ)*alpha) :=
            mul_nonneg (mul_nonneg (mul_nonneg heg hem) ht)
              (Real.rpow_nonneg (gauss_scale_pos _ (div_nonneg hR.le ht)).le _)
          have hh' := mul_le_mul_of_nonneg_right (le_max_right C (C*D^alpha)) hh
          change A^2+(C*D^alpha)*(eg*em)*t*gauss_scale (R/t)^((d : ℝ)*alpha) ≤
            A^2+E*(eg*em)*t*gauss_scale (R/t)^((d : ℝ)*alpha)
          dsimp only [E]
          nlinarith only [hh']
  · have hz : ∀ h : H, h = 0 := fun h => Classical.byContradiction (fun hh => hnonzero ⟨h,hh⟩)
    refine ⟨1,zero_lt_one,1,?_⟩
    intro Ymin Ymax P S hPX n hn hn1 fold hfold input
    dsimp only
    intro T eg em delta deltaNuis E hcond
    rcases hcond with ⟨-, -, hG,hM,hcons,hind,hover,hrange,hnuis,hradii,hinput,hy,hpin,hdelta,hdelta1⟩
    letI : IsProbabilityMeasure S.P_Z := (observation_loss_law S Ymin Ymax MY hy).1
    letI : IsProbabilityMeasure (sampleLaw S.P_Z n) := by unfold sampleLaw; infer_instance
    have hproj : ballProjection H kappa R hk hR
        (candidateTarget (propensity S,outcomeRegression S)) = kernelL2 (cubeMeasure d) (0 : H) := by
      obtain ⟨p,hp,hp'⟩ := Causalean.Mathlib.Analysis.convexProj_mem _
        (ballImage_nonempty H R hR) (ballImage_closed H kappa R hk hR)
        (ballImage_convex H kappa R hk hR) (candidateTarget (propensity S,outcomeRegression S))
      exact hp'.symm.trans (congrArg (kernelL2 (cubeMeasure d)) (hz p))
    have hevent : {s | ‖kernelL2 (cubeMeasure d) (T.1 s)-ballProjection H kappa R hk hR
        (candidateTarget (propensity S,outcomeRegression S))‖ ≤
        1*((sc.1 n+Real.sqrt (Real.log (8*(L : ℝ)/delta)/n))+sc.2 eg em)} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro s
      simp only [Set.mem_setOf_eq]
      rw [hproj]
      have hT : kernelL2 (cubeMeasure d) (T.1 s) = kernelL2 (cubeMeasure d) (0 : H) :=
        congrArg (kernelL2 (cubeMeasure d)) (hz (T.1 s))
      rw [hT,sub_self,norm_zero,one_mul]
      exact add_nonneg (add_nonneg (hsnonneg n) (Real.sqrt_nonneg _))
        (hnnonneg eg em hradii.1 hradii.2)
    rw [hevent,measure_univ]
    apply ENNReal.ofReal_le_one.mpr
    linarith only [hdelta,hnuis.2.1]

/-- For [a population norm exponent](hyp:r), assume [a positive RKHS radius](hyp:hR)
and [the separable continuous-kernel RKHS setup with bounded kernel diagonal](hyp:hk).
If [two scale pairs have identical sampling scales and identical nuisance scales
at nonnegative radii](hyp:hs), and [the doubly robust RKHS probability bound holds
for the second pair](hyp:h), then [the same bound holds for the first pair, with
the same radius, folds, clipping level, and outcome bound](goal). -/
lemma upperGuarantee_of_scaleAgreement (r : ℝ≥0∞) (R kappa co MY : ℝ)
    (hR : 0 < R) (L : ℕ) (hk : assumption_rkhs_setup H kappa)
    {sc canonical : Scales} (hs : scaleAgreement sc canonical)
    (h : upperGuarantee r R kappa co MY hR L hk canonical) :
    upperGuarantee r R kappa co MY hR L hk sc := by
  obtain ⟨C,hC,n0,hbound⟩ := h
  refine ⟨C,hC,n0,?_⟩
  intro Ymin Ymax P S hPX n hn hn1 fold hfold input
  dsimp only
  intro T eg em delta deltaNuis E hcond
  have hradii : 0 ≤ eg ∧ 0 ≤ em := hcond.2.2.2.2.2.2.2.2.2.1
  rw [hs.1, hs.2 eg em hradii.1 hradii.2]
  exact hbound Ymin Ymax P S hPX n hn hn1 fold hfold input T eg em delta deltaNuis E hcond

/-- In [positive dimension](hyp:hd), for [a population norm exponent](hyp:r)
[at least two](hyp:hr), assume [a positive RKHS radius](hyp:hR),
[at least one fold](hyp:hL), [the separable continuous-kernel RKHS setup with bounded
kernel diagonal](hyp:hk), and [either polynomial capacity and sup-norm interpolation
or the Gaussian kernel assumptions, with scales agreeing with the corresponding
formulas at nonnegative radii](hyp:hcase). Then [for sufficiently large samples,
every balanced-fold doubly robust RKHS loss minimizer under the observation and
nuisance conditions estimates the projected CATE within a constant times the sum
of the sampling scale, square-root logarithmic confidence term, and nuisance scale,
with probability at least one minus the estimation and nuisance failure probabilities](goal). -/
theorem lr_rkhs_upper (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r) (R kappa co MY : ℝ)
    (hR : 0 < R) (L : ℕ) (hL : 1 ≤ L) (hk : assumption_rkhs_setup H kappa)
    (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
    (p CLambda CInfinity sigma : ℝ) (sc : Scales)
    (hcase : assumption_pin_1 (mercer_system (cubeMeasure d) eigen) r R p CLambda CInfinity sigma sc) :
    upperGuarantee r R kappa co MY hR L hk sc := by
  rcases hcase with ⟨hcap, hi, hs⟩ | ⟨hg, hs⟩
  · exact upperGuarantee_of_scaleAgreement r R kappa co MY hR L hk hs
      (lr_rkhs_upper_canonical hd r hr R kappa co MY hR L hL hk eigen
        p CLambda CInfinity sigma _ (Or.inl ⟨hcap,hi,rfl⟩))
  · exact upperGuarantee_of_scaleAgreement r R kappa co MY hR L hk hs
      (lr_rkhs_upper_canonical hd r hr R kappa co MY hR L hL hk eigen
        p CLambda CInfinity sigma _ (Or.inr ⟨hg,rfl⟩))

end
end Papers.CateLrNov22.Prior
