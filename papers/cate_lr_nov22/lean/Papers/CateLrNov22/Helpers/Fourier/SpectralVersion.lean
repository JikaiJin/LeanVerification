module
public import Papers.CateLrNov22.Helpers.Fourier.Definitions

/-! Measurable versions of polynomially bounded spectral densities. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- If [a continuous positive semidefinite kernel profile is the normalized
inverse angular Fourier integral of a positive integrable density bounded above
and below by positive constants times (1 + squared frequency norm) to the power
minus α, with α above half the dimension](hyp:h), then [the density has a Borel
measurable version agreeing with it Lebesgue almost everywhere, representing the
same kernel and satisfying the same pointwise positivity and spectral bounds](goal). -/
-- @node: tiPacketSpectrum_priorVersion
lemma tiPacketSpectrum_priorVersion (d : ℕ) (Phi mu : Euclid d → ℝ)
    (alpha cm cp : ℝ) (h : Assumptions.tiPacketSpectrum d Phi mu alpha cm cp) :
    ∃ mu' : Euclid d → ℝ, mu' =ᵐ[volume] mu ∧
      Prior.assumption_ti_packet_kernel d Phi mu' ∧
      Prior.assumption_ti_packet_spectrum d mu' alpha cm cp := by
  classical
  rcases h with ⟨hK, hS⟩
  let v := hK.2.2.2.1.aestronglyMeasurable.mk mu
  have hv : Measurable v := by
    fun_prop
  let lo : Euclid d → ℝ := fun xi => cm*(1+‖xi‖^2)^(-alpha)
  let hi : Euclid d → ℝ := fun xi => cp*(1+‖xi‖^2)^(-alpha)
  have hlo : Measurable lo := by fun_prop
  have hhi : Measurable hi := by fun_prop
  have hpos (xi : Euclid d) : 0 < lo xi :=
    mul_pos hS.2.1 (Real.rpow_pos_of_pos (by positivity) _)
  have horder (xi : Euclid d) : lo xi ≤ hi xi :=
    mul_le_mul_of_nonneg_right hS.2.2.1 (Real.rpow_nonneg (by positivity) _)
  let S := {xi | 0 < v xi ∧ lo xi ≤ v xi ∧ v xi ≤ hi xi}
  have hSmeas : MeasurableSet S := by
    exact (measurableSet_lt measurable_const hv).inter
      ((measurableSet_le hlo hv).inter (measurableSet_le hv hhi))
  let mu' : Euclid d → ℝ := S.piecewise v lo
  have hm : Measurable mu' := by fun_prop
  have heq : mu' =ᵐ[volume] mu := by
    filter_upwards [hK.2.2.2.1.aestronglyMeasurable.ae_eq_mk] with xi hxi
    have hmem : xi ∈ S := by
      change 0 < v xi ∧ lo xi ≤ v xi ∧ v xi ≤ hi xi
      change mu xi = v xi at hxi
      rw [← hxi]
      exact ⟨hK.2.2.1 xi, hS.2.2.2 xi⟩
    exact (Set.piecewise_eq_of_mem S v lo hmem).trans hxi.symm
  have hbounds (xi : Euclid d) : 0 < mu' xi ∧ lo xi ≤ mu' xi ∧ mu' xi ≤ hi xi := by
    by_cases hmem : xi ∈ S
    · rw [show mu' xi = v xi from Set.piecewise_eq_of_mem S v lo hmem]
      exact hmem
    · rw [show mu' xi = lo xi from Set.piecewise_eq_of_notMem S v lo hmem]
      exact ⟨hpos xi, le_rfl, horder xi⟩
  refine ⟨mu', heq, ⟨hK.1, hK.2.1, hm, fun xi => (hbounds xi).1,
    hK.2.2.2.1.congr heq.symm, ?_⟩,
    hS.1, hS.2.1, hS.2.2.1, fun xi => (hbounds xi).2⟩
  intro x
  rw [hK.2.2.2.2 x]
  congr 1
  apply integral_congr_ae
  filter_upwards [heq] with xi hxi
  rw [hxi]

/-- If [the domain is bounded, Lebesgue measurable up to a null set, has nonempty
interior, and has boundary of zero Lebesgue measure](hyp:hD), and [the design is
a probability measure represented on that domain by an almost-everywhere
measurable density bounded pointwise between a positive lower constant and an
upper constant](hyp:hX), then [there is a Borel measurable density agreeing with
the original almost everywhere on the domain and representing the same design,
with the same density bounds and domain properties](goal). -/
-- @node: tiPacketDomainDesign_to_prior
lemma tiPacketDomainDesign_to_prior (d : ℕ) (PX : Measure (Euclid d))
    (Omega : Set (Euclid d)) (pX : Euclid d → ℝ) (cx Cx : ℝ)
    (hD : Assumptions.tiPacketDomain d Omega)
    (hX : Assumptions.tiPacketDesign d PX Omega pX cx Cx) :
    ∃ pX' : Euclid d → ℝ,
      pX' =ᵐ[volume.restrict Omega] pX ∧
      Prior.assumption_ti_packet_domain d PX Omega pX' cx Cx := by
  classical
  rcases hX with ⟨hprob, hcx, horder, hmeas, hbounds, hdensity⟩
  let v := hmeas.mk pX
  have hv : Measurable v := by
    fun_prop
  let S := {x | cx ≤ v x ∧ v x ≤ Cx}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const hv).inter
      (measurableSet_le hv measurable_const)
  let pX' : Euclid d → ℝ := S.piecewise v (fun _ => cx)
  have hm : Measurable pX' := by
    fun_prop
  have heq : pX' =ᵐ[volume.restrict Omega] pX := by
    filter_upwards [hmeas.ae_eq_mk, ae_restrict_mem₀ hD.2.1] with x hx hxO
    have hxS : x ∈ S := by
      change cx ≤ v x ∧ v x ≤ Cx
      change pX x = v x at hx
      rw [← hx]
      exact hbounds x hxO
    exact (Set.piecewise_eq_of_mem S v (fun _ => cx) hxS).trans hx.symm
  have hb (x : Euclid d) : cx ≤ pX' x ∧ pX' x ≤ Cx := by
    by_cases hxS : x ∈ S
    · rw [show pX' x = v x from Set.piecewise_eq_of_mem S v (fun _ => cx) hxS]
      exact hxS
    · rw [show pX' x = cx from Set.piecewise_eq_of_notMem S v (fun _ => cx) hxS]
      exact ⟨le_rfl, horder⟩
  refine ⟨pX', heq, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2,
    hcx, horder, hm, fun x _ => hb x, ?_⟩
  intro A hA
  rw [hdensity A hA]
  apply lintegral_congr_ae
  have heqA := ae_restrict_of_ae_restrict_of_subset
    (show A ∩ Omega ⊆ Omega from Set.inter_subset_right) heq
  filter_upwards [heqA] with x hx
  rw [hx]

end
end Papers.CateLrNov22
