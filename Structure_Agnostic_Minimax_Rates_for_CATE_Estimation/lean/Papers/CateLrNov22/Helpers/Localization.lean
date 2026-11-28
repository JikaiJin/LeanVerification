module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Prior.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions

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

-- PRIOR: Papers.CateLrNov22.Prior.assumption_localized_packet_setting
-- @node: ass:localized-packet-index
/-- The [localized packet exponent condition](goal) requires [the localization
exponent](hyp:p) to be strictly between zero and one. -/
def Assumptions.localizedPacketIndex := @Papers.CateLrNov22.Prior.assumption_localized_packet_setting

-- PRIOR: Papers.CateLrNov22.Prior.assumption_tiled_packet_exponent
-- @node: ass:tiled-packet-index
/-- The [tiled packet exponent condition](goal) requires [the tiling
exponent](hyp:p) to be strictly between zero and one. -/
def Assumptions.tiledPacketIndex := @Papers.CateLrNov22.Prior.assumption_tiled_packet_exponent

-- PRIOR: Papers.CateLrNov22.Prior.assumption_localized_rkhs_packing_family
-- @node: ass:flat-family
/-- For [a covariate measure](hyp:PX) on [a covariate space](hyp:X),
[an RKHS](hyp:H), [a population norm exponent](hyp:r), [a sample size](hyp:n),
[a family size](hyp:J), [a family of RKHS functions](hyp:psi),
[lower](hyp:cR) and [upper squared L² comparison constants](hyp:CR),
[a signed-sum Lr constant](hyp:Gamma), [a Hilbert energy constant](hyp:Lambda),
and [a radius](hyp:Rstar), the [localized flat family condition](goal) requires
a nonempty family, positive comparison and energy constants, the flat family
norm relations, and family size times energy constant at most sample size times
radius squared. -/
def Assumptions.flatFamily := @Papers.CateLrNov22.Prior.assumption_localized_rkhs_packing_family

-- PRIOR: Papers.CateLrNov22.Prior.flat_family
-- @node: ass:pin-15
/-- For [a covariate measure](hyp:PX) on [a covariate space](hyp:X),
[a population norm exponent](hyp:r), [a family size](hyp:J),
[a family of RKHS functions](hyp:psi), [lower](hyp:cR) and
[upper squared L² comparison constants](hyp:CR), [a signed-sum Lr
constant](hyp:Gamma), and [a Hilbert energy constant](hyp:Lambda), the
[flat family condition](goal) requires every real linear combination to have
finite L² norm with its square between the comparison constants times the
coefficient square sum, and every sign combination to have Lr norm at most
the signed-sum constant times the square root of the family size, with that
bound nonnegative, and squared Hilbert norm at most the energy constant times
the family size. -/
def Assumptions.pin15 := @Papers.CateLrNov22.Prior.flat_family

-- PRIOR: Papers.CateLrNov22.Prior.assumption_localized_packet
-- @node: ass:localized-packet
/-- For [a covariate measure](hyp:PX), [an RKHS](hyp:H), and
[a localization exponent](hyp:p), the [localized packet condition](goal)
asserts the existence of [a positive scale cutoff](step:1), [a positive common
lower constant](step:2), [a common upper constant at least as large](step:3),
and [at every positive scale up to the cutoff, an almost-everywhere strongly
measurable RKHS function with Hilbert norm at most one, L² norm between the
common constants times the scale, L¹ norm between the same constants times
the scale to the power one plus the exponent, and essential supremum at most
the upper constant times the scale to the power one minus the exponent](step:4). -/
def Assumptions.localizedPacket {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (PX : Measure X) (p : ℝ) : Prop :=
  ∃ tau0 ch Ch : ℝ,
    0 < tau0 ∧ -- @realizes \tau_0(common strictly positive threshold preceding all scales)
    0 < ch ∧ ch ≤ Ch ∧ -- @realizes c_h(common positive lower constant) ; @realizes C_h(common finite upper constant at least the lower constant)
    ∀ tau : ℝ, 0 < tau → tau ≤ tau0 → ∃ h : H, -- @realizes \tau(positive localization scale up to the common threshold) ; @realizes h(actual RKHS packet at the current positive scale)
      Prior.packetBounds PX p tau ch Ch ch Ch Ch h

/-- If [localized packets exist with separate positive constants for the L²,
L¹, and essential supremum bounds](hyp:hp), then [they also exist with one
common positive lower constant and one common upper constant for all these
bounds](goal). -/
-- @node: localizedPacket_of_prior
lemma localizedPacket_of_prior {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (PX : Measure X) (p : ℝ) (hp : Prior.assumption_localized_packet PX H p) :
    Assumptions.localizedPacket (H := H) PX p := by
  obtain ⟨tau0, c2, C2, c1, C1, Ci, htau0, hc2, hC2, hc1, hC1, hCi, hp⟩ := hp
  let ch := min c2 c1
  let Ch := max ch (max C2 (max C1 Ci))
  have hch : 0 < ch := lt_min hc2 hc1
  have hchCh : ch ≤ Ch := le_max_left _ _
  have hC2Ch : C2 ≤ Ch := (le_max_left _ _).trans (le_max_right _ _)
  have hC1Ch : C1 ≤ Ch :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCiCh : Ci ≤ Ch :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨tau0, ch, Ch, htau0, hch, hchCh, ?_⟩
  intro tau htau hsmall
  obtain ⟨h, hn, hm, h2lo, h2hi, h1lo, h1hi, hinfty⟩ := hp tau htau hsmall
  refine ⟨h, hn, hm, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) htau.le).trans h2lo
  · exact h2hi.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC2Ch htau.le))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg htau.le _)).trans h1lo
  · exact h1hi.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC1Ch (Real.rpow_nonneg htau.le _)))
  · exact hinfty.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCiCh (Real.rpow_nonneg htau.le _)))

-- PRIOR: Papers.CateLrNov22.Prior.assumption_tiled_packet
-- @node: ass:tiled-packet
/-- For [a covariate measure](hyp:PX), [an RKHS](hyp:H), and
[a tiling exponent](hyp:p), the [tiled packet condition](goal) asserts the
existence of [a positive scale cutoff](step:1), [a positive count
constant](step:2), [a positive Hilbert energy constant](step:3), [a positive
common lower norm constant](step:4), [a common upper norm constant at least
as large](step:5), and [at every positive scale up to the cutoff, a finite
family of pointwise disjoint packets, numbering at least the count constant
times the scale to the power minus twice the exponent, each with Hilbert norm
at most one, almost-everywhere strong measurability, L² and L¹ norms between
the common constants times the scale and its power one plus the exponent,
respectively, essential supremum at most the upper constant times the scale
to the power one minus the exponent, and every real linear combination having
squared Hilbert norm at most the energy constant times the coefficient square
sum](step:6). -/
def Assumptions.tiledPacket {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (PX : Measure X) (p : ℝ) : Prop :=
  ∃ tau0 cN CH ch Ch : ℝ,
    0 < tau0 ∧ -- @realizes \tau_0(common strictly positive tiling threshold)
    0 < cN ∧ -- @realizes c_N(positive count constant independent of scale)
    0 < CH ∧ -- @realizes C_H(positive energy constant preceding scale and coefficients)
    0 < ch ∧ ch ≤ Ch ∧ -- @realizes c_h(common positive lower constant) ; @realizes C_h(common upper constant)
    ∀ tau : ℝ, 0 < tau → tau ≤ tau0 → ∃ N : ℕ, ∃ h : Fin N → H, -- @realizes h_k(actual finite disjoint RKHS packet family at that scale)
      cN*tau^(-2*p) ≤ (N : ℝ) ∧
      (∀ j k, j ≠ k → Disjoint (Function.support (fun x => h j x))
        (Function.support (fun x => h k x))) ∧
      (∀ k, Prior.packetBounds PX p tau ch Ch ch Ch Ch (h k)) ∧
      ∀ b : Fin N → ℝ, ‖∑ k, b k • h k‖^2 ≤ CH*∑ k, b k^2

/-- If [tiled packets have pointwise disjoint supports and common lower and
upper norm constants](hyp:htiled), then [they satisfy the earlier tiled packet
condition with almost-everywhere disjointness and separate positive constants
for the L², L¹, and essential supremum bounds](goal). -/
-- @node: tiledPacket_to_prior
lemma tiledPacket_to_prior {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (PX : Measure X) (p : ℝ) (htiled : Assumptions.tiledPacket (H := H) PX p) :
    Prior.assumption_tiled_packet PX H p := by
  obtain ⟨tau0, cN, CH, ch, Ch, htau0, hcN, hCH, hch, hchCh, hf⟩ := htiled
  refine ⟨tau0, cN, CH, ch, Ch, ch, Ch, Ch,
    htau0, hcN, hCH, hch, hch.trans_le hchCh, hch, hch.trans_le hchCh,
    hch.trans_le hchCh, ?_⟩
  intro tau htau hsmall
  obtain ⟨N, h, hN, hdj, hb, he⟩ := hf tau htau hsmall
  refine ⟨N, h, hN, ?_, hb, he⟩
  intro j k hjk
  have hempty : {x | h j x ≠ 0 ∧ h k x ≠ 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.1 (hdj j k hjk) hx.1 hx.2
  rw [hempty, measure_empty]

-- @node: def:flat-radius
/-- For [an RKHS radius](hyp:R0), [an envelope bound](hyp:ci), and
[a kernel bound](hyp:kappa), the [flat radius](goal) is the smaller of the
RKHS radius and the envelope bound divided by one plus the kernel bound. -/
def flatRadius (R0 ci kappa : ℝ) : ℝ := min R0 (ci/(1+kappa)) -- @realizes R_*(minimum of R0 and the displayed envelope divided by one plus the kernel bound)

-- @node: def:flat-local-class
/-- For [a covariate measure](hyp:PX), [an RKHS](hyp:H), [a population norm
exponent](hyp:r), [a Hilbert norm radius](hyp:R0), [an essential supremum
bound](hyp:ci), and [an Lr radius](hyp:t) that [is strictly positive](hyp:ht),
a [flat local class member](goal) stores [an RKHS function whose Hilbert norm
is at most the Hilbert radius, whose population Lr norm is at most the
nonnegative part of the Lr radius, and whose essential supremum is at most
the nonnegative part of the envelope bound](hyp:element). -/
structure flatLocalClass {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] -- @realizes \Theta_r(actual H members satisfying all three population and Hilbert norm bounds)
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (PX : Measure X)
    (r : ℝ≥0∞) (R0 ci t : ℝ) (ht : 0 < t) where -- @realizes \Theta_r(family indexed only by strictly positive t)
  element : {f : H // f ∈ Prior.auxiliaryClass PX r R0 ci t} -- @realizes f(actual H member with all three stated norm bounds) ; @realizes \Theta_r(the constrained function carrier)

-- @node: def:flat-family-relations
/-- For [a covariate measure](hyp:PX), [an RKHS](hyp:H), [a population norm
exponent](hyp:r), [a family size](hyp:J), [lower](hyp:cR) and
[upper squared L² comparison constants](hyp:CR), [a signed-sum Lr
constant](hyp:Gamma), and [a Hilbert energy constant](hyp:Lambda), a
[family satisfying the flat family relations](goal) stores [RKHS functions
whose real linear combinations have finite L² norm with its square between
the comparison constants times the coefficient square sum, and whose sign
combinations have Lr norm at most the signed-sum constant times the square
root of the family size, with this bound nonnegative, and squared Hilbert
norm at most the energy constant times the family size](hyp:element). -/
structure flatFamilyRelations {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (PX : Measure X)
    (r : ℝ≥0∞) (J : ℕ) (cR CR Gamma Lambda : ℝ) where
  element : {psi : Fin J → H // Assumptions.pin15 PX r J psi cR CR Gamma Lambda}

-- PRIOR: Papers.CateLrNov22.Prior.assumption_localized_rkhs_packing_kl
-- @node: ass:flat-kl
/-- For [a covariate measure](hyp:PX), [an RKHS](hyp:H), [a population norm
exponent](hyp:r), [a Hilbert norm radius](hyp:R0), [an essential supremum
bound](hyp:ci), [an Lr radius](hyp:t), [a KL constant](hyp:CKL), [a sample
size](hyp:n), and [observation measures indexed by RKHS functions](hyp:P),
the [flat KL condition](goal) requires [every function satisfying these three
norm bounds to index a probability measure](step:1) and [the KL divergence
between the independent sample laws of any two such functions to be at most
the KL constant times the sample size times their squared population L²
distance](step:2).

The Lr and essential supremum bounds use the nonnegative parts of their
respective radii. The KL inequality compares extended real values and does
not separately require the KL constant to be positive. -/
def Assumptions.flatKl {X H Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (PX : Measure X) (r : ℝ≥0∞) (R0 ci t CKL : ℝ) (n : ℕ) (P : H → Measure Z) : Prop :=
  (∀ f ∈ Prior.auxiliaryClass PX r R0 ci t, IsProbabilityMeasure (P f)) ∧
  ∀ f ∈ Prior.auxiliaryClass PX r R0 ci t, ∀ g ∈ Prior.auxiliaryClass PX r R0 ci t,
    (InformationTheory.klDiv (sampleLaw (P f) n) (sampleLaw (P g) n)).toEReal ≤
      ((CKL * n * Prior.kernelNorm PX 2 (f-g)^2 : ℝ) : EReal)

end
end Papers.CateLrNov22
