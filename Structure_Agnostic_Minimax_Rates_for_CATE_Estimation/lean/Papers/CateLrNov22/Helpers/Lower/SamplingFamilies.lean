module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Helpers.Rates
public import Papers.CateLrNov22.Prior.Helpers.PositiveSpectralOrdering
public import Papers.CateLrNov22.Prior.Helpers.SamplingFamilyScale

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.sampling_families
-- @node: lem:sampling-families
/-- With [at least one covariate](hyp:hd) and [a separable RKHS with continuous
kernel nonzero somewhere](hyp:hk), [flat families exist with positive L²
comparison, signed-sum, and rate constants uniform over radii and sample sizes:
for every positive radius $R_s$ and all sufficiently large positive sample
sizes $n$, the family has positive size $J$ and a positive energy constant
$\Lambda$ satisfying $J\Lambda \le nR_s^2$, and $\sqrt{J/n}$ is at least a
positive constant times $R_s^{p/(1+p)}n^{-1/(2(1+p))}$, either at norm exponent
two under ordered Mercer eigenpairs and two-sided polynomial capacity bounds
with exponent $p$, or at every norm exponent at least two under tiled packets
with $0<p<1$; under the Gaussian RKHS assumption and the uniform cube measure,
the same family properties hold at every norm exponent at least two, with
lower bound a positive constant times $n^{-1/2}$ times the Gaussian scale
at $nR_s^2$ raised to half the covariate dimension](goal).

The flat family relations compare squared population L² norms of all real
linear combinations with coefficient square sums. They also bound each
sign combination's Lr norm by a constant times square root family size and
its squared Hilbert norm by the energy constant times family size. -/
lemma Results.samplingFamilies {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hd : 1 ≤ d) (hk : Assumptions.rkhsSetup H)
    (PX : Measure (Cube d)) [IsProbabilityMeasure PX]
    (p cl Cl sigma : ℝ) :
    (∀ data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data},
      Assumptions.capacityTwoSided data.1.1 p cl Cl →
      ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧ -- @realizes c_R(positive common lower squared L2 comparison constant preceding every sample size) ; @realizes C_R(positive common upper squared L2 comparison constant preceding every sample size) ; @realizes \Gamma(positive signed-sum Lr bound uniform in sample size)
      ∀ Rs : ℝ, 0 < Rs → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 1 ≤ n →
        ∃ J : ℕ, 1 ≤ J ∧ ∃ Lambda : ℝ, 0 < Lambda ∧ ∃ psi : Fin J → H, -- @realizes J(positive size of the constructed flat family) ; @realizes \psi_k(the chosen J actual RKHS functions) ; @realizes \psi_j(the same chosen finite RKHS family) ; @realizes \Lambda(positive family Hilbert energy bound at the chosen sample size)
          Assumptions.pin15 PX 2 J psi cR CR Gamma Lambda ∧
          (J : ℝ)*Lambda ≤ n*Rs^2 ∧
          cS*Rs^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ))) ∧
    (Assumptions.tiledPacketIndex p → Assumptions.tiledPacket (H := H) PX p →
      ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ r : ℝ≥0∞, 2 ≤ r → ∀ Rs : ℝ, 0 < Rs → ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∃ J : ℕ, 1 ≤ J ∧ ∃ Lambda : ℝ, 0 < Lambda ∧
        ∃ psi : Fin J → H, Assumptions.pin15 PX r J psi cR CR Gamma Lambda ∧
          (J : ℝ)*Lambda ≤ n*Rs^2 ∧
          cS*Rs^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ))) ∧
    (Prior.assumption_lr_minimax_gaussian_case d sigma (H := H) → PX = cubeMeasure d →
      ∃ cR CR Gamma cS : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < cS ∧
      ∀ r : ℝ≥0∞, 2 ≤ r → ∀ Rs : ℝ, 0 < Rs → ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∃ J : ℕ, 1 ≤ J ∧ ∃ Lambda : ℝ, 0 < Lambda ∧
        ∃ psi : Fin J → H, Assumptions.pin15 PX r J psi cR CR Gamma Lambda ∧
          (J : ℝ)*Lambda ≤ n*Rs^2 ∧
          cS*(n : ℝ)^(-1/2:ℝ)*gaussScale (n*Rs^2)^((d : ℝ)/2) ≤ Real.sqrt (J/(n : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro data hcap
    have hsetup := priorKernelSetup H hk
    obtain ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, hf⟩ :=
      Prior.mercer_sampling_families (Cube d) H PX p cl Cl (kernelBound H) data
        hsetup.2.2.2.1 hcap data.2.2.2.2.2.2.1
    refine ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, ?_⟩
    intro Rs hRs
    obtain ⟨n0, hn0⟩ := hf Rs hRs
    refine ⟨n0, ?_⟩
    intro n hn hn1
    obtain ⟨J, psi, Lambda, hp, hs⟩ := hn0 n hn hn1
    exact ⟨J, hp.1, Lambda, hp.2.2.2.2.1, psi, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2, hs⟩
  · intro hindex htiled
    have htiled' := tiledPacket_to_prior PX p htiled
    obtain ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, hf⟩ :=
      Prior.tiled_sampling_families (Cube d) H PX p hindex htiled'
    refine ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, ?_⟩
    intro r hr Rs hRs
    obtain ⟨n0, hn0⟩ := hf r hr Rs hRs
    refine ⟨n0, ?_⟩
    intro n hn hn1
    obtain ⟨J, psi, Lambda, hp, hs⟩ := hn0 n hn hn1
    exact ⟨J, hp.1, Lambda, hp.2.2.2.2.1, psi, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2, hs⟩
  · intro hgauss hPX
    subst PX
    obtain ⟨hsigma, e, he⟩ := hgauss
    obtain ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, hf⟩ :=
      Prior.gaussian_sampling_families_native d sigma hd hsigma
    refine ⟨cR, CR, Gamma, cS, hcR, hCR, hGamma, hcS, ?_⟩
    intro r hr Rs hRs
    obtain ⟨n0, hn0⟩ := hf r hr Rs hRs
    refine ⟨n0, ?_⟩
    intro n hn hn1
    obtain ⟨J, psi, Lambda, hp, hs⟩ := hn0 n hn hn1
    have htransport := Prior.sampling_gaussian_family_transport sigma e he
      r n J psi cR CR Gamma Lambda Rs hp
    exact ⟨J, htransport.1, Lambda, htransport.2.2.2.2.1,
      (fun j => e.symm (psi j)), htransport.2.2.2.2.2.1,
      htransport.2.2.2.2.2.2, hs⟩

end
end Papers.CateLrNov22
