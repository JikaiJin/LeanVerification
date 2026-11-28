module

public import Papers.CateLrNov22.Prior.Helpers.Common
public import StatLean.ConcentrationInequalities.Orlicz.Bernstein
public import StatLean.ConcentrationInequalities.Orlicz.Attainment
public import StatLean.ConcentrationInequalities.Orlicz.Generators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Causalean.Mathlib.Analysis.NormedSpace.FiniteNets
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Directional scalar Bernstein and its finite-net vector bound.

Adapted locally from the preserved native vector Bernstein proof. The scalar
engine is StatLean’s ψ₁ Bernstein theorem; the half-net is supplied by Causalean.
No earlier-paper module is imported. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators InnerProductSpace
namespace Papers.CateLrNov22.Prior.VectorBernstein

/-- If [each random vector is measurable](hyp:hW), then [its scalar projection onto any fixed direction is measurable](goal). -/
@[fun_prop] lemma directional_measurable {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (W : Fin N → Ω → Euclid q) (hW : ∀ i, Measurable (W i))
    (u : Euclid q) (i : Fin N) : Measurable (fun ω => ⟪u,W i ω⟫_ℝ) := by
  fun_prop

/-- If [the random vectors are mutually independent under the given measure](hyp:hW), then [their scalar projections onto a fixed direction are mutually independent under that measure](goal). -/
lemma directional_independent {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (W : Fin N → Ω → Euclid q) (μ : Measure Ω)
    (hW : iIndepFun W μ) (u : Euclid q) :
    iIndepFun (fun i ω => ⟪u,W i ω⟫_ℝ) μ := by
  exact hW.comp (fun _ x => ⟪u,x⟫_ℝ) (fun _ => by fun_prop)

/-- If [each random vector is integrable](hyp:hInt) and [has expectation zero](hyp:hMean), then [each scalar projection onto a fixed direction is integrable and has expectation zero](goal). -/
lemma directional_mean_zero {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (W : Fin N → Ω → Euclid q) (μ : Measure Ω)
    (hInt : ∀ i, Integrable (W i) μ) (hMean : ∀ i, ∫ ω, W i ω ∂μ=0)
    (u : Euclid q) (i : Fin N) :
    Integrable (fun ω => ⟪u,W i ω⟫_ℝ) μ ∧ (∫ ω, ⟪u,W i ω⟫_ℝ ∂μ)=0 := by
  refine ⟨(hInt i).const_inner u,?_⟩
  rw [integral_inner (hInt i) u,hMean i,inner_zero_right]

/-- For [a positive number N of observations](hyp:hN), suppose the random vectors are [measurable](hyp:hMeas), [mutually independent](hyp:hInd), [integrable](hyp:hInt), and [mean zero](hyp:hMean). If [A is positive](hyp:hA), [every projection onto the chosen direction has sub-exponential norm at most A](hyp:hNorm), and [t is nonnegative](hyp:ht), then [the probability that the absolute sum of these projections is at least t is at most $2\exp(-\min\{t^2/(16NA^2),t/(4A)\})$](goal). -/
lemma scalar_direction_bernstein {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (W : Fin N → Ω → Euclid q) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hN : 0 < N) (hMeas : ∀ i, Measurable (W i)) (hInd : iIndepFun W μ)
    (hInt : ∀ i, Integrable (W i) μ) (hMean : ∀ i, ∫ ω, W i ω ∂μ=0)
    (u : Euclid q) (A : ℝ) (hA : 0 < A)
    (hNorm : ∀ i, subExponentialNorm (fun ω => ⟪u,W i ω⟫_ℝ) μ ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : 0 ≤ t) :
    μ {ω | t ≤ |∑ i, ⟪u,W i ω⟫_ℝ|} ≤
      ENNReal.ofReal (2*Real.exp (-(min (t^2/(16*(N : ℝ)*A^2)) (t/(4*A))))) := by
  let K : Fin N → ℝ≥0 := fun _ => NNReal.mk A hA.le
  have hK : ∀ i, (0 : ℝ≥0) < K i := fun _ => hA
  have hBound : ∀ i, subExponentialNorm (fun ω => ⟪u,W i ω⟫_ℝ) μ ≤ (K i : ℝ≥0∞) := by
    intro i
    simpa only [K,ENNReal.ofReal_eq_coe_nnreal hA.le] using hNorm i
  have h := bernstein_subexponential hN (directional_measurable W hMeas u)
    (directional_independent W μ hInd u) (fun i => (directional_mean_zero W μ hInt hMean u i).2)
    hK hBound ht
  have hSum : (∑ i : Fin N, (K i : ℝ)^2)=(N : ℝ)*A^2 := by simp [K]
  have hUniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  have hSup : Finset.univ.sup K=NNReal.mk A hA.le := Finset.sup_const hUniv _
  rw [hSum,hSup] at h
  simpa only [NNReal.coe_mk,mul_assoc] using h

/-- If [a real random variable is measurable](hyp:hX) and [its sub-exponential norm is zero](hyp:hNorm), then [it is zero almost everywhere under the given measure](goal). -/
lemma subExponential_zero_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) (hNorm : subExponentialNorm X μ=0) : X =ᵐ[μ] 0 := by
  change orliczNorm psiOne X μ=0 at hNorm
  exact (orliczNorm_eq_zero_iff (psiOne_monotone.monotoneOn (Set.Ici 0)) (by simp) psiOne_tendsto_atTop hX.aemeasurable).mp hNorm
end Papers.CateLrNov22.Prior.VectorBernstein

set_option autoImplicit false
open scoped NNReal InnerProductSpace
namespace Papers.CateLrNov22.Prior.VectorBernstein
/-- If [every unit vector is within distance one half of a point in a finite set](hyp:hCover), then [the norm of any vector is at most twice the largest absolute inner product with a point in that set, taking this largest value to be zero for an empty set](goal). -/
lemma norm_le_two_sup_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E)
    (hCover : ∀ u : E, ‖u‖=1 → ∃ v ∈ s, ‖u-v‖ ≤ (1/2 : ℝ)) (w : E) :
    ‖w‖ ≤ 2*((s.sup (fun v => ‖⟪v,w⟫_ℝ‖₊) : ℝ≥0) : ℝ) := by
  classical
  by_cases hw : w=0
  · subst w
    simp only [norm_zero]
    positivity
  have hwNorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),inv_mul_cancel₀ hwNorm.ne']
  obtain ⟨v,hv,hNear⟩ := hCover u hu
  have hInner : ⟪u,w⟫_ℝ=‖w‖ := by
    dsimp only [u]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ hwNorm.ne',one_mul]
  have hErr : |⟪u-v,w⟫_ℝ| ≤ (1/2 : ℝ)*‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hNear (norm_nonneg w))
  have hMax : |⟪v,w⟫_ℝ| ≤ ((s.sup (fun x => ‖⟪x,w⟫_ℝ‖₊) : ℝ≥0) : ℝ) := by
    exact (show ‖⟪v,w⟫_ℝ‖₊ ≤ s.sup (fun x => ‖⟪x,w⟫_ℝ‖₊) from Finset.le_sup (f := fun x : E => ‖⟪x,w⟫_ℝ‖₊) hv)
  have hSplit : ‖w‖ ≤ |⟪v,w⟫_ℝ|+|⟪u-v,w⟫_ℝ| := by
    have hId : ⟪v,w⟫_ℝ+⟪u-v,w⟫_ℝ=‖w‖ := by rw [inner_sub_left,hInner];ring
    rw [← hId]
    exact (le_abs_self _).trans (abs_add_le _ _)
  linarith
end Papers.CateLrNov22.Prior.VectorBernstein

namespace Papers.CateLrNov22.Prior.VectorBernstein
open MeasureTheory
open scoped ENNReal BigOperators
/-- For [an extended nonnegative tail bound b](hyp:b), suppose [a finite set covers every unit vector to within distance one half](hyp:hCover), [t is nonnegative](hyp:ht), and [each projection onto a point in the set exceeds t in absolute value on a set of measure at most b](hyp:hTail). Then [the set where the vector norm exceeds twice t has measure at most the number of covering points times b](goal). -/
lemma norm_tail_union {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset E)
    (hCover : ∀ u : E, ‖u‖=1 → ∃ v ∈ s, ‖u-v‖ ≤ (1/2 : ℝ))
    (V : Ω → E) (t : ℝ) (ht : 0 ≤ t) (b : ℝ≥0∞)
    (hTail : ∀ v ∈ s, μ {ω | t < |⟪v,V ω⟫_ℝ|} ≤ b) :
    μ {ω | 2*t < ‖V ω‖} ≤ (s.card : ℝ≥0∞)*b := by
  classical
  have hSubset : {ω | 2*t < ‖V ω‖} ⊆ ⋃ v ∈ s, {ω | t < |⟪v,V ω⟫_ℝ|} := by
    intro ω hω
    change 2*t < ‖V ω‖ at hω
    by_contra hn
    have hAll : ∀ v ∈ s, |⟪v,V ω⟫_ℝ| ≤ t := by
      intro v hv
      by_contra hv'
      exact hn (Set.mem_iUnion_of_mem v (Set.mem_iUnion_of_mem hv (lt_of_not_ge hv')))
    have hSup : s.sup (fun v => ‖⟪v,V ω⟫_ℝ‖₊) ≤ NNReal.mk t ht := by
      apply Finset.sup_le
      intro v hv
      exact hAll v hv
    have hNorm := norm_le_two_sup_inner s hCover (V ω)
    have hSup' : ((s.sup (fun v => ‖⟪v,V ω⟫_ℝ‖₊) : ℝ≥0) : ℝ) ≤ t := hSup
    linarith
  calc
    μ {ω | 2*t < ‖V ω‖} ≤ μ (⋃ v ∈ s, {ω | t < |⟪v,V ω⟫_ℝ|}) := measure_mono hSubset
    _ ≤ ∑ v ∈ s, μ {ω | t < |⟪v,V ω⟫_ℝ|} := measure_biUnion_finset_le s _
    _ ≤ ∑ _v ∈ s, b := Finset.sum_le_sum hTail
    _ = (s.card : ℝ≥0∞)*b := by simp
end Papers.CateLrNov22.Prior.VectorBernstein

set_option autoImplicit false
namespace Papers.CateLrNov22.Prior.VectorBernstein
/-- If [N is positive](hyp:hN), [A is positive](hyp:hA), and [L is nonnegative](hyp:hL), then [at the threshold $t=4A(\sqrt{NL}+L)$, both Bernstein exponents $t^2/(16NA^2)$ and $t/(4A)$ are at least L](goal). -/
lemma scalar_threshold_min (N A L : ℝ) (hN : 0 < N) (hA : 0 < A) (hL : 0 ≤ L) :
    L ≤ min ((4*A*(Real.sqrt (N*L)+L))^2/(16*N*A^2))
      ((4*A*(Real.sqrt (N*L)+L))/(4*A)) := by
  apply le_min
  · apply (le_div_iff₀ (by positivity : 0 < 16*N*A^2)).mpr
    have hS := Real.sq_sqrt (mul_nonneg hN.le hL)
    have hSpos := Real.sqrt_nonneg (N*L)
    have hLower : 4*A*Real.sqrt (N*L) ≤ 4*A*(Real.sqrt (N*L)+L) := by nlinarith
    have hSquares := (sq_le_sq₀ (by positivity : 0 ≤ 4*A*Real.sqrt (N*L)) (by positivity : 0 ≤ 4*A*(Real.sqrt (N*L)+L))).mpr hLower
    nlinarith
  · apply (le_div_iff₀ (by positivity : 0 < 4*A)).mpr
    have := Real.sqrt_nonneg (N*L)
    nlinarith
/-- If [the failure level δ is positive](hyp:hδ) and [less than one](hyp:hδ1), then [the covering entropy $q\log 5+\log(2/δ)$ is at most $4(q+\log(2/δ))$](goal). -/
lemma confidence_entropy (q : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (q : ℝ)*Real.log 5+Real.log (2/δ) ≤ 4*((q : ℝ)+Real.log (2/δ)) := by
  have hLog5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<5)
    linarith
  have hLogδ : 0 ≤ Real.log (2/δ) := Real.log_nonneg (by
    apply (le_div_iff₀ hδ).mpr
    linarith)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith
/-- If [δ is positive](hyp:hδ) and [L is at least $q\log 5+\log(2/δ)$](hyp:hL), then [the covering-adjusted tail bound $2\cdot5^q\exp(-L)$ is at most δ](goal). -/
lemma entropy_tail (q : ℕ) (δ L : ℝ) (hδ : 0 < δ)
    (hL : (q : ℝ)*Real.log 5+Real.log (2/δ) ≤ L) :
    2*(5 : ℝ)^q*Real.exp (-L) ≤ δ := by
  have hExp : (5 : ℝ)^q*(2/δ) ≤ Real.exp L := by
    calc
      _ = Real.exp ((q : ℝ)*Real.log 5+Real.log (2/δ)) := by
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ)<5),Real.exp_log (by positivity : 0<2/δ)]
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hL
  have hCancel : Real.exp L*Real.exp (-L)=1 := by rw [← Real.exp_add]; simp
  calc
    2*(5 : ℝ)^q*Real.exp (-L) = ((5 : ℝ)^q*(2/δ))*δ*Real.exp (-L) := by field_simp
    _ ≤ Real.exp L*δ*Real.exp (-L) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp hδ.le) (Real.exp_pos _).le
    _ = δ := by calc
      _ = δ*(Real.exp L*Real.exp (-L)) := by ring
      _ = δ := by rw [hCancel,mul_one]
end Papers.CateLrNov22.Prior.VectorBernstein


namespace Papers.CateLrNov22.Prior.VectorBernstein
open Papers.CateLrNov22.Prior.VectorBernstein
/-- If [each random vector is measurable](hyp:hMeas) and [each of its projections onto a unit vector has sub-exponential norm zero](hyp:hNorm), then [the sum of the random vectors is zero almost everywhere](goal). -/
lemma sum_zero_ae_of_directional_zero {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (W : Fin N → Ω → Euclid q) (μ : Measure Ω)
    (hMeas : ∀ i, Measurable (W i))
    (hNorm : ∀ i u, ‖u‖=1 → subExponentialNorm (fun ω => ⟪u,W i ω⟫_ℝ) μ=0) :
    (fun ω => ∑ i, W i ω) =ᵐ[μ] 0 := by
  classical
  obtain ⟨s,hUnit,hCover,hCard⟩ :=
    Causalean.Mathlib.Analysis.NormedSpace.exists_half_net_card_le_five_pow_finrank
      (Euclid q)
  have hAll : ∀ᵐ ω ∂μ, ∀ v : s, ∀ i : Fin N, ⟪(v : Euclid q),W i ω⟫_ℝ=0 := by
    apply ae_all_iff.mpr
    intro v
    apply ae_all_iff.mpr
    intro i
    exact subExponential_zero_ae μ _ (directional_measurable W hMeas v i) (hNorm i v (hUnit v v.property))
  filter_upwards [hAll] with ω hω
  have hInner : ∀ v ∈ s, ⟪v,∑ i, W i ω⟫_ℝ=0 := by
    intro v hv
    simp only [inner_sum]
    exact Finset.sum_eq_zero (fun i _ => hω ⟨v,hv⟩ i)
  have hBound := norm_le_two_sup_inner s hCover (∑ i, W i ω)
  have hSup : s.sup (fun v => ‖⟪v,∑ i, W i ω⟫_ℝ‖₊)=0 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro v hv
      simp [hInner v hv]
    · exact zero_le
  rw [hSup] at hBound
  exact norm_eq_zero.mp (le_antisymm (by simpa using hBound) (norm_nonneg _))
end Papers.CateLrNov22.Prior.VectorBernstein

namespace Papers.CateLrNov22.Prior.VectorBernstein
/-- If [N is positive](hyp:hN), [A is nonnegative](hyp:hA), and [B is nonnegative](hyp:hB), then [the sum threshold $2\cdot4A(\sqrt{N(4B)}+4B)$ divided by N is at most $32A(\sqrt{B/N}+B/N)$](goal). -/
lemma mean_threshold (N A B : ℝ) (hN : 0 < N) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    N⁻¹*(2*(4*A*(Real.sqrt (N*(4*B))+4*B))) ≤
      32*A*(Real.sqrt (B/N)+B/N) := by
  have hRoot : Real.sqrt (N*(4*B))=2*Real.sqrt N*Real.sqrt B := by
    rw [Real.sqrt_mul hN.le,Real.sqrt_mul (by norm_num : (0 : ℝ)≤4)]
    norm_num
    ring
  have hQuot : N⁻¹*Real.sqrt (N*(4*B))=2*Real.sqrt (B/N) := by
    rw [hRoot,Real.sqrt_div hB]
    calc
      _ = 2*Real.sqrt B*(Real.sqrt N/N) := by ring
      _ = 2*Real.sqrt B*(Real.sqrt N)⁻¹ := by rw [Real.sqrt_div_self]
      _ = _ := by ring
  have hId : N⁻¹*(2*(4*A*(Real.sqrt (N*(4*B))+4*B))) =
      16*A*Real.sqrt (B/N)+32*A*(B/N) := by
    calc
      _ = 8*A*(N⁻¹*Real.sqrt (N*(4*B)))+32*A*(B/N) := by ring
      _ = _ := by rw [hQuot]; ring
  rw [hId]
  have := Real.sqrt_nonneg (B/N)
  nlinarith
end Papers.CateLrNov22.Prior.VectorBernstein

namespace Papers.CateLrNov22.Prior.VectorBernstein
open Papers.CateLrNov22.Prior.VectorBernstein
/-- For [a positive sample size N](hyp:hN), suppose the q-dimensional random vectors are [measurable](hyp:hMeas), [mutually independent](hyp:hInd), [integrable](hyp:hInt), and [mean zero](hyp:hMean). If [A is nonnegative](hyp:hA), [δ is positive](hyp:hδ) and [less than one](hyp:hδ1), and [all unit-direction projections have sub-exponential norm at most A](hyp:hNorm), then [with probability at least $1-δ$, the sample mean has norm at most $32A(\sqrt{(q+\log(2/δ))/N}+(q+\log(2/δ))/N)$](goal). -/
lemma vector_bernstein_bound {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (W : Fin N → Ω → Euclid q) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hN : 0 < N) (hMeas : ∀ i, Measurable (W i)) (hInd : iIndepFun W μ)
    (hInt : ∀ i, Integrable (W i) μ) (hMean : ∀ i, ∫ ω, W i ω ∂μ=0)
    (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hNorm : ∀ i u, ‖u‖=1 → subExponentialNorm (fun ω => ⟪u,W i ω⟫_ℝ) μ ≤ ENNReal.ofReal A) :
    1-ENNReal.ofReal δ ≤ μ {ω | ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖ ≤
      32*A*(Real.sqrt (((q : ℝ)+Real.log (2/δ))/N)+((q : ℝ)+Real.log (2/δ))/N)} := by
  classical
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  have hLog : 0 ≤ Real.log (2/δ) := Real.log_nonneg (by apply (le_div_iff₀ hδ).mpr; linarith)
  let B : ℝ := (q : ℝ)+Real.log (2/δ)
  have hB : 0 ≤ B := add_nonneg (Nat.cast_nonneg _) hLog
  by_cases hA0 : A=0
  · have hZero : (fun ω => ∑ i, W i ω)=ᵐ[μ] 0 := sum_zero_ae_of_directional_zero W μ hMeas (by
      intro i u hu
      have := hNorm i u hu
      exact le_antisymm (by simpa [hA0] using this) (by positivity))
    have hFull : μ {ω | ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖ ≤
        32*A*(Real.sqrt (B/N)+B/N)}=1 := by
      apply (mem_ae_iff_prob_eq_one (by
        apply measurableSet_le _ measurable_const
        fun_prop)).mp
      filter_upwards [hZero] with ω hω
      simp [hω,hA0]
    change 1-ENNReal.ofReal δ ≤ μ {ω | ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖ ≤ 32*A*(Real.sqrt (B/N)+B/N)}
    rw [hFull]
    exact tsub_le_self
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  let L : ℝ := 4*B
  let t : ℝ := 4*A*(Real.sqrt ((N : ℝ)*L)+L)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨s,hUnit,hCover,hCard⟩ :=
    Causalean.Mathlib.Analysis.NormedSpace.exists_half_net_card_le_five_pow_finrank
      (Euclid q)
  have hScalar : ∀ u ∈ s, μ {ω | t < |⟪u,∑ i, W i ω⟫_ℝ|} ≤ ENNReal.ofReal (2*Real.exp (-L)) := by
    intro u hu
    calc
      _ ≤ μ {ω | t ≤ |∑ i, ⟪u,W i ω⟫_ℝ|} := by
        apply measure_mono
        intro ω hω
        change t < |⟪u,∑ i, W i ω⟫_ℝ| at hω
        change t ≤ |∑ i, ⟪u,W i ω⟫_ℝ|
        simpa only [inner_sum] using hω.le
      _ ≤ ENNReal.ofReal (2*Real.exp (-(min (t^2/(16*(N : ℝ)*A^2)) (t/(4*A))))) :=
        scalar_direction_bernstein W μ hN hMeas hInd hInt hMean u A hAp (fun i => hNorm i u (hUnit u hu)) t ht
      _ ≤ ENNReal.ofReal (2*Real.exp (-L)) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        exact neg_le_neg (scalar_threshold_min (N : ℝ) A L hNr hAp hL)
  have hTail : μ {ω | 2*t < ‖∑ i, W i ω‖} ≤ ENNReal.ofReal δ := by
    calc
      _ ≤ (s.card : ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-L)) := norm_tail_union μ s hCover _ t ht _ hScalar
      _ ≤ ((5 : ℝ≥0∞)^q)*ENNReal.ofReal (2*Real.exp (-L)) := by
        have hc : (s.card : ℝ≥0∞) ≤ (5 : ℝ≥0∞)^q := by
          exact_mod_cast (show s.card ≤ 5^q by simpa using hCard)
        exact mul_le_mul hc le_rfl (by positivity) (by positivity)
      _ = ENNReal.ofReal ((5 : ℝ)^q*(2*Real.exp (-L))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        simp
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by
        have hEntropy : (q : ℝ)*Real.log 5+Real.log (2/δ) ≤ L := confidence_entropy q δ hδ hδ1
        have := entropy_tail q δ L hδ hEntropy
        nlinarith)
  let R : ℝ := 32*A*(Real.sqrt (B/N)+B/N)
  have hMeanScale : (N : ℝ)⁻¹*(2*t) ≤ R := mean_threshold (N : ℝ) A B hNr hA hB
  have hBad : μ {ω | R < ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖} ≤ ENNReal.ofReal δ := by
    apply (measure_mono (show {ω | R < ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖} ⊆ {ω | 2*t < ‖∑ i, W i ω‖} from ?_)).trans hTail
    intro ω hω
    change R < ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖ at hω
    by_contra hn
    have hnorm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (inv_nonneg.mpr hNr.le)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hNr.le)] at hω
    linarith
  have hGood : MeasurableSet {ω | ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖ ≤ R} := by
    apply measurableSet_le _ measurable_const
    fun_prop
  change 1-ENNReal.ofReal δ ≤ μ {ω | ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖ ≤ R}
  apply tsub_le_iff_right.mpr
  calc
    1 = μ {ω | ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖ ≤ R}+μ {ω | R < ‖(N : ℝ)⁻¹ • ∑ i, W i ω‖} := by
      simpa only [measure_univ,Set.compl_ofPred,not_le] using (measure_add_measure_compl (μ := μ) hGood).symm
    _ ≤ _ := add_le_add le_rfl hBad
end Papers.CateLrNov22.Prior.VectorBernstein
