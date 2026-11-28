module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Helpers.BinaryModel
public import Papers.CateLrNov22.Helpers.Localization
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Papers.CateLrNov22.Prior.Helpers.Rates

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

-- PRIOR: Papers.CateLrNov22.Prior.lr_exponents
-- @node: def:lr-rate-parameters
/-- For [a norm exponent](hyp:r) [at least two](hyp:hr), [an outcome-regression error radius](hyp:epsilonG) [that is nonnegative](hyp:hG), and [a propensity error radius](hyp:epsilonM) [that is nonnegative](hyp:hM), the [five rate parameters](goal) are the exponent truncated at four, four divided by that truncated exponent minus one, the product of the radii, their minimum, and their maximum; an infinite exponent is truncated to four. -/
def lrRateParameters := @Papers.CateLrNov22.Prior.lr_exponents -- @realizes \bar r(Prior tuple of truncated exponent interpolation exponent product minimum and maximum radii) ; @realizes \alpha_r(Prior tuple of truncated exponent interpolation exponent product minimum and maximum radii) ; @realizes q(Prior tuple of truncated exponent interpolation exponent product minimum and maximum radii) ; @realizes \varepsilon_-(Prior tuple of truncated exponent interpolation exponent product minimum and maximum radii) ; @realizes \varepsilon_+(Prior tuple of truncated exponent interpolation exponent product minimum and maximum radii)

-- PRIOR: Papers.CateLrNov22.Prior.gauss_scale
-- @node: def:gauss-scale
/-- At [a real argument t](hyp:t), the [Gaussian logarithmic scale](goal) equals $1+\log(e+t)/\log(e+\log(e+t))$, with natural logarithms. -/
def gaussScale := @Papers.CateLrNov22.Prior.gauss_scale -- @realizes \ell(one plus the exact natural-log ratio on nonnegative arguments)

-- PRIOR: Papers.CateLrNov22.Prior.polynomialNuisance
-- @node: def:poly-zero-convention
/-- For [a norm exponent](hyp:r), [outcome-regression and propensity error radii](hyp:epsilonG,epsilonM), [an RKHS radius R](hyp:R), and [a polynomial exponent p](hyp:p), the [polynomial nuisance scale](goal) is zero when the product q of the error radii is zero, and otherwise is the minimum of $R^{p\alpha/(1+p\alpha)}q^{1/(1+p\alpha)}$ and the smaller radius times the larger radius raised to $\bar r/2-1$, where the truncated exponent $\bar r$ is four for an infinite exponent and otherwise the smaller of r and four, and $\alpha=4/\bar r-1$. -/
def polyZeroConvention := @Papers.CateLrNov22.Prior.polynomialNuisance

-- PRIOR: Papers.CateLrNov22.Prior.gaussianNuisance
-- @node: def:gauss-zero-convention
/-- For [a norm exponent](hyp:r), [outcome-regression and propensity error radii](hyp:epsilonG,epsilonM), [an RKHS radius R](hyp:R), and [a covariate dimension d](hyp:d), the [Gaussian nuisance scale](goal) is zero when the product q of the error radii is zero, and otherwise is the minimum of $q\ell(R/q)^{d\alpha}$ and the smaller radius times the larger radius raised to $\bar r/2-1$, where ell is the Gaussian logarithmic scale, $\bar r$ truncates r at four with infinity mapped to four, and $\alpha=4/\bar r-1$. -/
def gaussZeroConvention := @Papers.CateLrNov22.Prior.gaussianNuisance

-- @node: def:sampling-effective-size
/-- For [a sample size n](hyp:n) [at least one](hyp:hn) and [a radius Rstar](hyp:Rstar) [that is positive](hyp:hRstar), the [effective sample size](goal) is n times Rstar squared. -/
def samplingEffectiveSize (n : ℕ) (hn : 1 ≤ n) (Rstar : ℝ) (hRstar : 0 < Rstar) : ℝ := (n : ℝ)*Rstar^2 -- @realizes n_*(positive real effective size for n at least one and a fixed positive radius)

-- @node: ass:pin-10
/-- The [Gaussian scale comparison condition](goal) requires that, for every positive multiplier b, there exist [a positive lower comparison constant](step:1) and [a positive upper comparison constant](step:2) such that [the Gaussian logarithmic scale at bz lies between these constants times its value at z, uniformly over nonnegative z](step:3). -/
def Assumptions.pin10 : Prop := ∀ b : ℝ, 0 < b → ∃ c C : ℝ,
  0 < c ∧ 0 < C ∧ ∀ z : ℝ, 0 ≤ z →
    c*gaussScale z ≤ gaussScale (b*z) ∧ gaussScale (b*z) ≤ C*gaussScale z

-- @node: ass:pin-3
/-- For [a polynomial exponent](hyp:p) and [a Gaussian bandwidth](hyp:sigma), the [kernel alternative for localized lower bounds](goal) requires either a valid localized-packet exponent and localized packets under the uniform cube measure, or the Gaussian minimax kernel condition. -/
def Assumptions.pin3 {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (p sigma : ℝ) : Prop :=
  (Assumptions.localizedPacketIndex p ∧ Assumptions.localizedPacket (H := H) (cubeMeasure d) p) ∨
    Prior.assumption_lr_minimax_gaussian_case d sigma (H := H)

-- @node: ass:pin-6
/-- For [a polynomial exponent](hyp:p) and [a Gaussian bandwidth](hyp:sigma), the [kernel condition for localized lower bounds](goal) is the same alternative: a valid localized-packet exponent together with localized packets under the uniform cube measure, or the Gaussian minimax kernel condition. -/
def Assumptions.pin6 {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (p sigma : ℝ) : Prop := Assumptions.pin3 (H := H) p sigma

-- PRIOR: Papers.CateLrNov22.Prior.critical_radius
-- @node: def:critical-radius
/-- For [an RKHS on the covariate cube](hyp:H) [satisfying the RKHS setup condition](hyp:hk), [a covariate probability law](hyp:PX), [an ordered Mercer system](hyp:data), [an RKHS radius R](hyp:R) [that is positive](hyp:hR), [a complexity constant C0](hyp:C0) [that is positive](hyp:hC0), [a fold count L](hyp:L) [at least one](hyp:hL), [a sample size n](hyp:n) [at least one](hyp:hn), and [a confidence parameter delta](hyp:delta) [greater than zero](hyp:hd) [and less than one](hyp:hd1), the [pair of critical radii](goal) consists of the infimum of positive radii whose square dominates C0 times the square root of the sum of eigenvalues scaled by four R squared and truncated at the squared radius, divided by n, and that radius plus $\sqrt{C0\log(8L/\delta)/n}$. -/
def criticalRadius {d : ℕ} (H : Type*) [NormedAddCommGroup H] -- @realizes \rho_n(minimal spectral critical radius and its displayed confidence increment) ; @realizes \rho_{n,\delta}(minimal spectral critical radius and its displayed confidence increment)
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H) (PX : Measure (Cube d)) [IsProbabilityMeasure PX]
    (data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data})
    (R C0 : ℝ) (hR : 0 < R) (hC0 : 0 < C0)
    (L n : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ n) (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1) :=
  Prior.critical_radius data.1.1 R C0 L n delta

-- PRIOR: Papers.CateLrNov22.Prior.gaussian_kernel
-- @node: def:gaussian-kernel
/-- In [dimension d](hyp:d), for [a bandwidth sigma](hyp:sigma) [that is positive](hyp:hsigma) and [two points x and y in the unit cube](hyp:x,y), the [Gaussian kernel](goal) is the exponential of minus the squared Euclidean distance between the points divided by twice sigma squared. -/
def gaussianKernel (d : ℕ) (sigma : ℝ) (hsigma : 0 < sigma) (x y : Cube d) : ℝ := -- @realizes K_\sigma(actual cube Gaussian exponential kernel)
  Prior.gaussian_kernel d sigma x y

-- PRIOR: Papers.CateLrNov22.Prior.polynomialSampling, Papers.CateLrNov22.Prior.polynomialNuisance
-- @node: def:poly-rates
/-- For [a norm exponent r](hyp:r) [at least two](hyp:hr), [an outcome-regression error radius](hyp:eg) [that is nonnegative](hyp:heg), [a propensity error radius](hyp:em) [that is nonnegative](hyp:hem), [an RKHS radius R](hyp:R) [that is positive](hyp:hR), [a polynomial exponent p](hyp:p) [greater than zero](hyp:hp) [and less than one](hyp:hp1), and [a sample size n](hyp:n) [at least one](hyp:hn), the [polynomial rate pair](goal) consists of the sampling scale $R^{p/(1+p)}n^{-1/(2(1+p))}$ and the polynomial nuisance scale, with the latter set to zero when the product of the error radii is zero. -/
def polyRates (r : ℝ≥0∞) (hr : 2 ≤ r) (eg em R p : ℝ) -- @realizes S_{\rm poly}(exact polynomial sampling and nuisance rates with the zero-product branch) ; @realizes N_{{\rm poly},r}(exact polynomial sampling and nuisance rates with the zero-product branch)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (hR : 0 < R) (hp : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :=
  (Prior.polynomialSampling r eg em R p n, Prior.polynomialNuisance r eg em R p)

-- PRIOR: Papers.CateLrNov22.Prior.gaussianSampling, Papers.CateLrNov22.Prior.gaussianNuisance
-- @node: def:gauss-rates
/-- For [a norm exponent r](hyp:r) [at least two](hyp:hr), [an outcome-regression error radius](hyp:eg) [that is nonnegative](hyp:heg), [a propensity error radius](hyp:em) [that is nonnegative](hyp:hem), [an RKHS radius R](hyp:R) [that is positive](hyp:hR), [a sample size n](hyp:n) [at least one](hyp:hn), and [a covariate dimension d](hyp:d) [at least one](hyp:hd), the [Gaussian rate pair](goal) consists of the sampling scale $n^{-1/2}\ell(nR^2)^{d/2}$ and the Gaussian nuisance scale, with the latter set to zero when the product of the error radii is zero. -/
def gaussRates (r : ℝ≥0∞) (hr : 2 ≤ r) (eg em R : ℝ) -- @realizes S_{\rm gau}(exact Gaussian sampling and nuisance rates with the zero-product branch) ; @realizes N_{{\rm gau},r}(exact Gaussian sampling and nuisance rates with the zero-product branch)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (hR : 0 < R) (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :=
  (Prior.gaussianSampling r eg em R n d, Prior.gaussianNuisance r eg em R d)

/-- For [a pair of sampling and nuisance scales](hyp:sc) and [a canonical pair](hyp:canonical), [agreement on the paper's domain](goal) means [equal sampling scales at every positive integer sample size](step:1) and [equal nuisance scales at every pair of nonnegative error radii](step:2). -/
def scaleAgreement (sc canonical : Prior.Scales) : Prop :=
  (∀ n : ℕ, 1 ≤ n → sc.1 n = canonical.1 n) ∧
  ∀ eg em : ℝ, 0 ≤ eg → 0 ≤ em → sc.2 eg em = canonical.2 eg em

-- @node: ass:pin-2
/-- For [eigenvalues and RKHS functions](hyp:data), [a norm exponent r](hyp:r), [an RKHS radius R](hyp:R), [a polynomial exponent p](hyp:p), [lower and upper spectral constants](hyp:cl,Cl), [an interpolation constant](hyp:Ci), [a Gaussian bandwidth](hyp:sigma), and [sampling and nuisance scales](hyp:sc), the [rate assumptions](goal) require [a positive RKHS radius](step:1), [a norm exponent at least two](step:2), and [either polynomial capacity and uniform interpolation together with tiled packets or, when r equals two, localized packets and two-sided capacity, with both scales agreeing with the polynomial formulas; or the Gaussian minimax kernel condition with both scales agreeing with the Gaussian formulas](step:3). -/
def Assumptions.pin2 {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (data : (ℕ → ℝ) × (ℕ → H))
    (r : ℝ≥0∞) (R p cl Cl Ci sigma : ℝ) (sc : Prior.Scales) : Prop :=
  0 < R ∧ 2 ≤ r ∧ -- @realizes N_r(positive RKHS radius and norm index at least two in both branches)
  ((Assumptions.capacityCond data.1 p Cl ∧ Assumptions.lInfty (cubeMeasure d) H p Ci ∧
    ((Assumptions.tiledPacketIndex p ∧ Assumptions.tiledPacket (H := H) (cubeMeasure d) p) ∨
      (r = 2 ∧ Assumptions.localizedPacketIndex p ∧
        Assumptions.localizedPacket (H := H) (cubeMeasure d) p ∧ Assumptions.capacityTwoSided data.1 p cl Cl)) ∧
    scaleAgreement sc (Prior.polynomialScales r R p)) ∨ -- @realizes S(nonnegative deterministic sampling function at positive integer sample sizes) ; @realizes S_n(sampling and nuisance functions fixed together by the selected kernel branch) ; @realizes N_r(sampling and nuisance functions fixed together by the selected kernel branch)
  (Prior.assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
    scaleAgreement sc (Prior.gaussianScales r R d)))

-- @node: ass:pin-4
/-- For [eigenvalues and RKHS functions](hyp:data), [an RKHS radius](hyp:R), [a polynomial exponent](hyp:p), [lower and upper spectral constants](hyp:cl,Cl), [an interpolation constant](hyp:Ci), [a Gaussian bandwidth](hyp:sigma), [sampling and nuisance scales](hyp:sc), [an overlap margin](hyp:c), and [a reference family containing the constant pair](hyp:C), the [population L2 rate assumptions](goal) require [the reference-family condition at that margin](step:1) and [the rate assumptions with norm exponent two](step:2). -/
def Assumptions.pin4 {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (data : (ℕ → ℝ) × (ℕ → H))
    (R p cl Cl Ci sigma : ℝ) (sc : Prior.Scales) (c : ℝ)
    (C : {C : Set (Prior.Candidate (Cube d)) // Prior.constantPair (Cube d) ∈ C}) : Prop :=
  referenceFamily c C ∧
  Assumptions.pin2 data (2 : ℝ≥0∞) R p cl Cl Ci sigma sc

-- @node: ass:pin-5
/-- For [eigenvalues and RKHS functions](hyp:data), [a norm exponent r](hyp:r), [an RKHS radius](hyp:R), [a polynomial exponent](hyp:p), [lower and upper spectral constants](hyp:cl,Cl), [an interpolation constant](hyp:Ci), [a Gaussian bandwidth](hyp:sigma), [sampling and nuisance scales](hyp:sc), [an overlap margin](hyp:c), and [a reference family containing the constant pair](hyp:C), the [higher-moment rate assumptions](goal) require [the reference-family condition at that margin](step:1), [r at least four](step:2), and [either polynomial capacity, uniform interpolation, a valid tiled-packet exponent and tiled packets, with the sampling scale equal to the polynomial formula at positive sample sizes; or the Gaussian minimax kernel condition with the sampling scale equal to the Gaussian formula at positive sample sizes](step:3). -/
def Assumptions.pin5 {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (data : (ℕ → ℝ) × (ℕ → H))
    (r : ℝ≥0∞) (R p cl Cl Ci sigma : ℝ) (sc : Prior.Scales) (c : ℝ)
    (C : {C : Set (Prior.Candidate (Cube d)) // Prior.constantPair (Cube d) ∈ C}) : Prop :=
  referenceFamily c C ∧ 4 ≤ r ∧
  ((Assumptions.capacityCond data.1 p Cl ∧ Assumptions.lInfty (cubeMeasure d) H p Ci ∧
      Assumptions.tiledPacketIndex p ∧ Assumptions.tiledPacket (H := H) (cubeMeasure d) p ∧
      (∀ n : ℕ, 1 ≤ n → sc.1 n = (Prior.polynomialScales r R p).1 n)) ∨
    (Prior.assumption_lr_minimax_gaussian_case d sigma (H := H) ∧
      (∀ n : ℕ, 1 ≤ n → sc.1 n = (Prior.gaussianScales r R d).1 n)))

/-- For [a norm exponent r](hyp:r), if [the rate assumptions hold for the eigenvalues, RKHS functions, radius, spectral and interpolation constants, bandwidth, and scales under consideration](hyp:hcase), then [there exists a pair of scales agreeing with the original sampling scale at every positive sample size and with the original nuisance scale at all nonnegative radii, and satisfying the earlier formulation of the rate assumptions](goal). -/
lemma pin2_priorScales {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (data : (ℕ → ℝ) × (ℕ → H))
    (r : ℝ≥0∞) (R p cl Cl Ci sigma : ℝ) (sc : Prior.Scales)
    (hcase : Assumptions.pin2 data r R p cl Cl Ci sigma sc) :
    ∃ sc' : Prior.Scales, scaleAgreement sc sc' ∧
      Prior.assumption_pin_2 data r R p cl Cl Ci sigma sc' := by
  rcases hcase.2.2 with ⟨hcap, hinfty, hpacket, hs⟩ | ⟨hgauss, hs⟩
  · refine ⟨((Prior.polynomialScales r R p).1, sc.2), ⟨hs.1, fun _ _ _ _ => rfl⟩,
      Or.inl ⟨⟨hcap, hinfty, ?_⟩, ⟨rfl, hs.2⟩⟩⟩
    rcases hpacket with ⟨hindex, htiled⟩ | ⟨hr2, hindex, hlocal, htwo⟩
    · exact Or.inl (tiledPacket_to_prior (cubeMeasure d) p htiled)
    · obtain ⟨tau0, ch, Ch, htau0, hch, hchCh, hlocal⟩ := hlocal
      have hCh : 0 < Ch := hch.trans_le hchCh
      exact Or.inr ⟨hr2,
        ⟨tau0, ch, Ch, ch, Ch, Ch, htau0, hch, hCh, hch, hCh, hCh, hlocal⟩,
        htwo⟩
  · exact ⟨((Prior.gaussianScales r R d).1, sc.2),
      ⟨hs.1, fun _ _ _ _ => rfl⟩, Or.inr ⟨hgauss, rfl, hs.2⟩⟩

/-- For [a norm exponent r](hyp:r) and [a reference family containing the constant pair](hyp:C), if [the higher-moment rate assumptions hold for this family, the overlap margin, the eigenvalues and RKHS functions, the radius, the spectral and interpolation constants, the bandwidth, and the scales](hyp:hcase), then [there exists a pair of scales agreeing with the original sampling scale at positive sample sizes and with the original nuisance scale at all nonnegative radii, and satisfying the earlier higher-moment rate assumptions](goal). -/
lemma pin5_priorScales {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (data : (ℕ → ℝ) × (ℕ → H))
    (r : ℝ≥0∞) (R p cl Cl Ci sigma : ℝ) (sc : Prior.Scales)
    (c : ℝ) (C : {C : Set (Prior.Candidate (Cube d)) // Prior.constantPair (Cube d) ∈ C})
    (hcase : Assumptions.pin5 data r R p cl Cl Ci sigma sc c C) :
    ∃ sc' : Prior.Scales, scaleAgreement sc sc' ∧
      Prior.assumption_pin_9 data r R p cl Cl Ci sigma sc' := by
  rcases hcase.2.2 with ⟨hcap, hinfty, hindex, htiled, hs⟩ | ⟨hgauss, hs⟩
  · exact ⟨((Prior.polynomialScales r R p).1, sc.2), ⟨hs, fun _ _ _ _ => rfl⟩,
      hcase.2.1, Or.inl ⟨hcap, hinfty, tiledPacket_to_prior (cubeMeasure d) p htiled, rfl⟩⟩
  · exact ⟨((Prior.gaussianScales r R d).1, sc.2), ⟨hs, fun _ _ _ _ => rfl⟩,
      hcase.2.1, Or.inr ⟨hgauss, rfl⟩⟩

end
end Papers.CateLrNov22
