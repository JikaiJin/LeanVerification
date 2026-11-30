module
public import Papers.GeneralFunctional.PlmNonlinearComponents
public import Papers.GeneralFunctional.Case1HellingerComponents
public import Papers.GeneralFunctional.Case1RiskComponents
public import Papers.GeneralFunctional.AteCubeComponents
public import Papers.GeneralFunctional.TestingComponents
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PlmProductComponents
open PlmLawComponents PlmNonlinearComponents

/-- For [the binary joint density `p`](hyp:p), [the covariate evaluation point `x`](hyp:x), define [the balancing weight sqrt(g(1−g))(1−2g) formed from the raw binary propensity g of p](goal).

Names the original weighted treatment-variance function used to balance the PLM sign profiles. -/
noncomputable def balanceWeight {X : Type*} (p : (X × Bool) × Bool → ℝ) (x : X) : ℝ :=
  Real.sqrt (binaryPropensity p x*(1-binaryPropensity p x))*(1-2*binaryPropensity p x)

/-- For [the function `p` with input and output type `(X × Bool) × Bool → ℝ`](hyp:p); [the real parameter `θ, u, v`](hyp:θ,u,v); [the parameter `o` in `(X × Bool) × Bool`](hyp:o), [Names the fixed-amplitude signed density profile whose multiplication by each paired sign gives the nonlinear PLM perturbation](goal). -/
noncomputable def densityProfile {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (o : (X × Bool) × Bool) : ℝ :=
  cellCoefficient (binaryPropensity p o.1.1) (rawOutcomeMean p o.1.1) (adjustedSlope θ u v) u v o.1.2 o.2*
    Real.sqrt (binaryPropensity p o.1.1*(1-binaryPropensity p o.1.1))

/-- [Identifies the actual nonlinear density as the anchor plus the fixed density profile times its sign](goal). -/
lemma density_as_profile {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (Δ : X → ℝ) (o : (X × Bool) × Bool) :
    nonlinearDensity p θ u v Δ o=p o+Δ o.1.1*densityProfile p θ u v o := by
  dsimp only [nonlinearDensity,densityProfile]
  ring

/-- Assume [`p` is measurable](hyp:hp). Then [The actual signed density profile is measurable for a measurable anchor density](goal). -/
lemma profile_measurable {X : Type*} [MeasurableSpace X] (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) (θ u v : ℝ) :
    Measurable (densityProfile p θ u v) := by
  have h := (density_measurable p hp θ u v (fun _ => 1) measurable_const).sub hp
  have hEq : (fun o => nonlinearDensity p θ u v (fun _ => 1) o-p o)=densityProfile p θ u v := by
    funext o
    dsimp only [nonlinearDensity,densityProfile]
    ring
  change Measurable (fun o => nonlinearDensity p θ u v (fun _ => 1) o-p o) at h
  rwa [hEq] at h

/-- [The signed profile sums to zero over all treatment and outcome cells at every covariate value](goal). -/
lemma profile_covariate_mass_zero {X : Type*} (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ) (x : X) :
    binaryCovariateMass (densityProfile p θ u v) x=0 := by
  simp only [binaryCovariateMass,binaryTreatmentMass,densityProfile,cellCoefficient,Bool.false_eq_true,↓reduceIte]
  ring

/-- With [the bound `1 ≤ K`](hyp:hK); [the equality `↑PX = ateCubeReference K`](hyp:hU); [absolute integrability of `w` under `↑PX`](hyp:hw), [Constructs a genuine dyadic paired partition balancing the constant and any integrable signed weight under the original uniform cube law](goal). -/
lemma paired_partition_for_weight (K : ℕ) (hK : 1 ≤ K) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K))=ateCubeReference K) (w : AteCube K → ℝ)
    (hw : Integrable w (PX : Measure (AteCube K))) (k : ℕ) :
    ∃ B : Fin (2^k) × Bool → Set (AteCube K),Definitions.IsPairedPartition B ∧
      (∀ j,(PX : Measure (AteCube K)).real (B j)=((2*(2^k) : ℕ) : ℝ)⁻¹) ∧
      ∀ j,(∫ x in B j,w x ∂(PX : Measure (AteCube K)))=(((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ x,w x ∂(PX : Measure (AteCube K))) := by
  classical
  obtain ⟨f,hf⟩ := AteCubeComponents.polynomial_family K PX hU ⟨0,hK⟩
  let weights : Fin 2 → AteCube K → ℝ := ![fun _ => 1,w]
  have hWeights : Assumptions.HamSandwichIntegrableWeights (PX : Measure (AteCube K)) 2 weights := by
    intro j
    fin_cases j
    · exact integrable_const 1
    · exact hw
  obtain ⟨C,hMeas,hDis,hCover,hEqual⟩ := CorHamSandwichImplication (PX : Measure (AteCube K)) 2 f weights hf hWeights (k+1) (Nat.succ_pos k)
  let e : (Fin (2^k) × Bool) ≃ Fin (2^(k+1)) := Fintype.equivFinOfCardEq (by simp [Nat.pow_succ])
  let B := fun j => C (e j)
  have hB : Definitions.IsPairedPartition B := by
    refine ⟨fun j => hMeas (e j),?_,?_⟩
    · intro i j hij
      exact hDis (e i) (e j) (fun h => hij (e.injective h))
    · apply Set.eq_univ_of_forall
      intro x
      have hx : x ∈ ⋃ i,C i := by rw [hCover];trivial
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨e.symm i,by simpa only [B,Equiv.apply_symm_apply] using hi⟩
  have hCoef : (1/(2^(k+1) : ℕ) : ℝ)=(((2*(2^k) : ℕ) : ℝ))⁻¹ := by simp only [Nat.pow_succ,Nat.mul_comm,one_div]
  refine ⟨B,hB,?_,?_⟩
  · intro j
    have h : (∫ x in B j,(1 : ℝ) ∂(PX : Measure (AteCube K)))=(((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ x,(1 : ℝ) ∂(PX : Measure (AteCube K))) := by
      simpa only [B,weights,Matrix.cons_val_zero,hCoef] using hEqual (e j) 0
    simpa [measureReal_def] using h
  · intro j
    simpa only [B,weights,Matrix.cons_val_one,Matrix.cons_val_zero,hCoef] using hEqual (e j) 1

/-- Assume [the quantitative bound `1 ≤ K`](hyp:hK), and [the identity `(PX : Measure (AteCube K))=ateCubeReference K`](hyp:hU), and [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p`](hyp:hp), and [the identity `Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX`](hyp:hX). Then [Constructs the original actual PLM balanced paired partition and centered measurable sign profiles for every cube dimension at least one](goal).

The conclusion in notation is `∃ B, ∃ (hB : Definitions.IsPairedPartition B), (∀ (j : Fin (2 ^ k) × Bool), (↑PX).real (B j) = (↑(2 * 2 ^ k))⁻¹) ∧ ∀ (signs : Fin (2 ^ k) → Bool), ∫ (x : AteCube K), PlmProductComponents.balanceWeight p x * Definitions.GeneralPairedBump (2 ^ k) ⋯ B hB signs x ∂↑PX = 0`. -/
lemma balanced_partition (K : ℕ) (hK : 1 ≤ K) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K))=ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX) (k : ℕ) :
    ∃ B : Fin (2^k) × Bool → Set (AteCube K),∃ hB : Definitions.IsPairedPartition B,
      (∀ j,(PX : Measure (AteCube K)).real (B j)=((2*(2^k) : ℕ) : ℝ)⁻¹) ∧
      ∀ signs : Fin (2^k) → Bool,
        (∫ x,balanceWeight p x*Definitions.GeneralPairedBump (2^k) (by positivity) B hB signs x ∂(PX : Measure (AteCube K)))=0 := by
  have hInt : Integrable (balanceWeight p) (PX : Measure (AteCube K)) := by
    change Integrable (fun x => balanceWeight p x) (PX : Measure (AteCube K))
    simpa only [balanceWeight,mul_one] using balance_weight_integrable PX Phat p hp hX (fun _ => 1) measurable_const
      (ae_of_all _ (fun _ => by norm_num))
  obtain ⟨B,hB,hMass,hWeight⟩ := paired_partition_for_weight K hK PX hU (balanceWeight p) hInt k
  refine ⟨B,hB,hMass,?_⟩
  intro signs
  have hBal : ∀ i,(∫ x in B (i,true),balanceWeight p x ∂(PX : Measure (AteCube K)))=
      ∫ x in B (i,false),balanceWeight p x ∂(PX : Measure (AteCube K)) := by intro i;rw [hWeight,hWeight]
  have hCenter := (PairedBumpComponents.weighted_bump_integrable_centered (PX : Measure (AteCube K))
    (by positivity : 0 < 2^k) B hB signs (balanceWeight p) hInt hBal).2
  simpa only [mul_comm] using hCenter

/-- Assume [the density representation `RepresentsDensity (binaryReference (PX : Measure X)) Phat p`](hyp:hp), and [the identity `Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX`](hyp:hX), and [positivity `0 < l`](hyp:hl), and [the quantitative bound `|θ| ≤ 1`](hyp:hθ), and [the almost-everywhere bounds `∀ᵐ o ∂binaryReference (PX : Measure X),l ≤ p o ∧ p o ≤ U`](hyp:hBox), and [the quantitative bound `|u| ≤ parameterCap l r`](hyp:hu), and [the quantitative bound `|v| ≤ parameterCap l r`](hyp:hv). Then [Proves integrability and the original uniform half-lower-density bound on the actual profile using only the source almost-everywhere density box](goal).

The conclusion in notation is `Integrable (PlmProductComponents.densityProfile p θ u v) (binaryReference ↑PX) ∧ eLpNorm (PlmProductComponents.densityProfile p θ u v) ⊤ (binaryReference ↑PX) ≤ ENNReal.ofReal (l / 2)`. -/
lemma profile_bounds {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (l U r θ u v : ℝ) (hl : 0 < l) (hθ : |θ| ≤ 1)
    (hBox : ∀ᵐ o ∂binaryReference (PX : Measure X),l ≤ p o ∧ p o ≤ U)
    (hu : |u| ≤ parameterCap l r) (hv : |v| ≤ parameterCap l r) :
    Integrable (densityProfile p θ u v) (binaryReference (PX : Measure X)) ∧
      eLpNorm (densityProfile p θ u v) ⊤ (binaryReference (PX : Measure X)) ≤ ENNReal.ofReal (l/2) := by
  let μ := binaryReference (PX : Measure X)
  have hMass := covariate_mass_one PX Phat p hp hX
  have hCellsZ := (Measure.ae_ae_of_ae_prod hBox).mono fun _ h => Measure.ae_count_iff.mp h
  have hCellsX := (Measure.ae_ae_of_ae_prod hCellsZ).mono fun _ h => Measure.ae_count_iff.mp h
  have hBoundX : ∀ᵐ x ∂(PX : Measure X),∀ d y,|densityProfile p θ u v ((x,d),y)| ≤ l/2 := by
    filter_upwards [hMass,hCellsX] with x hm hb
    intro d y
    have h := density_change_bound p θ u v (fun _ => 1) x hm (fun d y => hl.le.trans (hb d y).1)
      hθ (hu.trans (min_le_left _ _)) (hv.trans (min_le_left _ _)) (by norm_num) d y
    have hEq : nonlinearDensity p θ u v (fun _ => 1) ((x,d),y)-p ((x,d),y)=densityProfile p θ u v ((x,d),y) := by
      dsimp only [nonlinearDensity,densityProfile];ring
    rw [hEq] at h
    have hCap : parameterCap l r ≤ l/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := (PX : Measure X).prod (Measure.count : Measure Bool)) (ν := (Measure.count : Measure Bool))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (PX : Measure X)) (ν := (Measure.count : Measure Bool))).ae hBoundX)
  have hBound : ∀ᵐ o ∂μ,|densityProfile p θ u v o| ≤ l/2 := hLift.mono fun o ho => ho o.1.2 o.2
  have hInt : Integrable (densityProfile p θ u v) μ := by
    let : IsFiniteMeasure μ := by dsimp only [μ,binaryReference];infer_instance
    exact Integrable.of_bound (profile_measurable p hp.1 θ u v).aestronglyMeasurable (l/2)
      (hBound.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)
  refine ⟨hInt,?_⟩
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (hBound.mono fun o ho => by simpa only [Real.norm_eq_abs] using ho)

/-- With [absolute integrability of `(PlmProductComponents.densityProfile p θ u v)` under `(binaryReference ↑PX)`](hyp:hInt), [The actual signed profile has zero integral over every lifted covariate set, supplying all direction cell balances without extra weights](goal). -/
lemma profile_cell_integral_zero {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (p : (X × Bool) × Bool → ℝ) (θ u v : ℝ)
    (hInt : Integrable (densityProfile p θ u v) (binaryReference (PX : Measure X))) (A : Set X) :
    (∫ o in (fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A,densityProfile p θ u v o ∂binaryReference (PX : Measure X))=0 := by
  have hW := Case1RiskComponents.training_weight_properties (PX : Measure X) (Measure.count : Measure Bool) (Measure.count : Measure Bool)
    (densityProfile p θ u v) hInt
  have hZero : (fun x => ∫ d : Bool,∫ y : Bool,densityProfile p θ u v ((x,d),y) ∂Measure.count ∂Measure.count)=(fun _ => (0 : ℝ)) := by
    funext x
    change marginalDensity (Measure.count : Measure Bool) (marginalDensity (Measure.count : Measure Bool) (densityProfile p θ u v)) x=0
    rw [covariate_mass_formula,profile_covariate_mass_zero]
  change (∫ o in {o : (X × Bool) × Bool | o.1.1 ∈ A},densityProfile p θ u v o ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))=0
  rw [hW.2.2 A,hZero]
  simp


/-- Assume [positivity of `m`](hyp:hm); [the numerical bounds `n ≤ m`](hyp:hsize); [measurable nonnegative density representation of the probability law (`DensityRepresentative μ P p`)](hyp:hP); [law-by-law density representation (`∀ (a : Fin m → Bool), DensityRepresentative μ (Q a) (q a)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition fun x => B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities (fun x => P) (fun a x => Q a) fun x => B`)](hyp:hcell); [dependence of each cell density only on its corresponding parameter coordinate (`Assumptions.HypercubeCoordinateLocality (fun a x => q a) fun x => B`)](hyp:hlocal); [prior averaging of each alternative density to its baseline density (`Assumptions.HypercubeCentering (fun x => μ) (fun x => p) (fun a x => q a) fun x => ⟨(PMF.uniformOfFintype Bool).toMeasure, PlmProductComponents.single_population_bound._proof_1⟩`)](hyp:hcenter); [joint measurability of the parameter-indexed density separately for each population (`Assumptions.Bk6 fun a x => q a`)](hyp:hjoint); [the quantified bounds `∀ (i : Fin m) (a : Fin m → Bool), (ENNReal.ofReal ((↑P).real (B i)))⁻¹ * ∫⁻ (x : X) in B i, extendedChiSquareIntegrand (p x) (q a x) ∂μ ≤ 1`](hyp:hchi); [the pointwise identities or nonvanishing requirements `∀ (i : Fin m), (↑P).real (B i) = (↑m)⁻¹`](hyp:hmass). Then [The complete original single-population fuzzy mixture theorem gives the exact full-IID Hellinger bound from derived equal cell masses and normalized divergence bounds](goal).

In notation: `ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi fun x => ↑P) ((PMF.uniformOfFintype (Fin m → Bool)).toMeasure.bind fun a => Measure.pi fun x => ↑(Q a))) ≤ ENNReal.ofReal (Real.exp 1 * ↑n ^ 2 / (2 * ↑m))`. -/
lemma single_population_bound {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) [SigmaFinite μ] (P : ProbabilityMeasure X) (Q : (Fin m → Bool) → ProbabilityMeasure X)
    (p : X → ℝ) (q : (Fin m → Bool) → X → ℝ) (B : Fin m → Set X) (n : ℕ) (hm : 0 < m) (hsize : n ≤ m)
    (hP : DensityRepresentative μ P p) (hQ : ∀ a,DensityRepresentative μ (Q a) (q a))
    (hpartition : Assumptions.HypercubePartition (S := 1) (fun _ => B))
    (hcell : Assumptions.HypercubeCellProbabilities (S := 1) (fun _ => P) (fun a _ => Q a) (fun _ => B))
    (hlocal : Assumptions.HypercubeCoordinateLocality (S := 1) (fun a _ => q a) (fun _ => B))
    (hcenter : Assumptions.HypercubeCentering (S := 1) (fun _ => μ) (fun _ => p) (fun a _ => q a)
      (fun _ => ⟨(PMF.uniformOfFintype Bool).toMeasure,by infer_instance⟩))
    (hjoint : Assumptions.Bk6 (S := 1) (fun a _ => q a))
    (hchi : ∀ i a,(ENNReal.ofReal ((P : Measure X).real (B i)))⁻¹*
      (∫⁻ x in B i,extendedChiSquareIntegrand (p x) (q a x) ∂μ) ≤ 1)
    (hmass : ∀ i,(P : Measure X).real (B i)=(m : ℝ)⁻¹) :
    ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (P : Measure X)))
      ((PMF.uniformOfFintype (Fin m → Bool)).toMeasure.bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure X))))) ≤
      ENNReal.ofReal (Real.exp 1*(n : ℝ)^2/(2*(m : ℝ))) := by
  classical
  let π : Fin m → ProbabilityMeasure Bool := fun _ => ⟨(PMF.uniformOfFintype Bool).toMeasure,by infer_instance⟩
  let params := Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P) (fun a _ => Q a)
    (fun _ => p) (fun a _ => q a) (fun _ => B) (fun _ => n) (by decide : 0 < 1) hm
  have hb : params.1 ≤ 1 := by
    apply iSup_le;intro s
    apply iSup_le;intro i
    apply iSup_le;intro a
    simpa only [ENNReal.ofReal_inv_of_pos (hcell s i).1] using hchi i a
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hpmax : params.2.1=(m : ℝ)⁻¹ := by
    change (⨆ _ : Fin 1,⨆ i : Fin m,(P : Measure X).real (B i))=_
    simp only [hmass,ciSup_const]
  have hocc : Assumptions.HypercubeOccupancy n params.2.1 params.1 1 := by
    refine ⟨by norm_num,?_⟩
    rw [hpmax,max_eq_left hb]
    simp only [mul_one,ENNReal.ofReal_one]
    have hcast : (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hsize
    calc
      _ ≤ (m : ℝ≥0∞)*(m : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hmr,ENNReal.ofReal_natCast]
        gcongr
      _ = 1 := ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.ne_of_gt hm)) (by simp)
  have hBound := hellinger_single_sample_specialization μ P Q π p q B n 1 hm hP hQ hpartition hcell hlocal hcenter hjoint
    Case1HellingerComponents.extended_chiSquare_conventions.1 Case1HellingerComponents.extended_chiSquare_conventions.2 hocc
  have hprior : Measure.pi (fun i => (π i : Measure Bool))=(PMF.uniformOfFintype (Fin m → Bool)).toMeasure :=
    AteHellingerFoundations.uniform_bool_product m
  rw [hprior] at hBound
  change ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure _ _) ≤
    ENNReal.ofReal (Real.exp 1/2)*(n : ℝ≥0∞)^2*ENNReal.ofReal params.2.1*params.1^2 at hBound
  rw [hpmax] at hBound
  have hb2 : params.1^2 ≤ (1 : ℝ≥0∞) := by simpa using pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ params.1) hb 2
  refine hBound.trans ?_
  calc
    _ ≤ ENNReal.ofReal (Real.exp 1/2)*(n : ℝ≥0∞)^2*ENNReal.ofReal ((m : ℝ)⁻¹)*1 := by gcongr
    _ = ENNReal.ofReal (Real.exp 1*(n : ℝ)^2/(2*(m : ℝ))) := by
      rw [mul_one,show (n : ℝ≥0∞)=ENNReal.ofReal (n : ℝ) by simp]
      rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring


/-- With [`p` representing the density of `P` relative to `(binaryReference ↑PX)`](hyp:hp); [the equality `P.map ⋯ = PX`](hyp:hX), [The original actual fixed covariate marginal identifies each lifted anchor density integral with the same covariate cell probability](goal). -/
lemma anchor_cell_integral {X : Type*} [MeasurableSpace X]
    (PX : ProbabilityMeasure X) (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure X)) P p)
    (hX : P.map (measurable_fst.comp measurable_fst).aemeasurable=PX) (A : Set X) :
    (∫ o in (fun o : (X × Bool) × Bool => o.1.1) ⁻¹' A,p o ∂binaryReference (PX : Measure X))=(PX : Measure X).real A := by
  have hI := DensityPresentationComponents.represented_density_integrable _ P p hp
  have hW := Case1RiskComponents.training_weight_properties (PX : Measure X) (Measure.count : Measure Bool) (Measure.count : Measure Bool) p hI
  have hEq : (fun x => ∫ d : Bool,∫ y : Bool,p ((x,d),y) ∂Measure.count ∂Measure.count) =ᵐ[(PX : Measure X)] (fun _ => (1 : ℝ)) := by
    filter_upwards [covariate_mass_one PX P p hp hX] with x hx
    change marginalDensity (Measure.count : Measure Bool) (marginalDensity (Measure.count : Measure Bool) p) x=1
    rw [covariate_mass_formula]
    exact hx
  change (∫ o in {o : (X × Bool) × Bool | o.1.1 ∈ A},p o ∂((PX : Measure X).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))=(PX : Measure X).real A
  rw [hW.2.2 A]
  calc
    _ = ∫ x in A,(1 : ℝ) ∂(PX : Measure X) := integral_congr_ae (hEq.filter_mono ae_restrict_le)
    _ = _ := by simp [measureReal_def]

/-- Assume [`p` represents the density of `Phat` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hp); [`Phat.map (measurable_fst.comp measurable_fst).aemeasurable` equals `PX`](hyp:hX); [`l` is positive](hyp:hl); [`|θ|` is at most `1`](hyp:hθ); [for almost every `o ∂binaryReference (PX : Measure (AteCube K))`, `l` is at most `p o` and `p o` is at most `U`](hyp:hBox); [`|u|` is at most `parameterCap l r`](hyp:hu); [`|v|` is at most `parameterCap l r`](hyp:hv); [the cells form the specified complete disjoint measurable paired partition (`Definitions.IsPairedPartition B`)](hyp:hB); [for every `j`, `(PX : Measure (AteCube K)).real (B j)` equals `((2*m : ℕ) : ℝ)⁻¹`](hyp:hMass); [`m` is positive](hyp:hm); [`2` is at most `m`](hyp:hm2); [`n` is at most `m`](hyp:hsize); [for every `a`, `(nonlinearDensity p θ u v (Definitions.GeneralPairedBump m hm B hB a))` represents the density of `(Q a)` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hQ). Then [Proves the actual full single-sample PLM mixture Hellinger bound with all original likelihood,cell,locality,centering and measurability conditions discharged](goal). -/
lemma paired_plm_hellinger {K m : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hX : Phat.map (measurable_fst.comp measurable_fst).aemeasurable=PX)
    (l U r θ u v : ℝ) (hl : 0 < l) (hθ : |θ| ≤ 1)
    (hBox : ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hu : |u| ≤ parameterCap l r) (hv : |v| ≤ parameterCap l r)
    (B : Fin m × Bool → Set (AteCube K)) (hB : Definitions.IsPairedPartition B)
    (hMass : ∀ j,(PX : Measure (AteCube K)).real (B j)=((2*m : ℕ) : ℝ)⁻¹)
    (hm : 0 < m) (hm2 : 2 ≤ m) (n : ℕ) (hsize : n ≤ m)
    (Q : (Fin m → Bool) → ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (hQ : ∀ a,RepresentsDensity (binaryReference (PX : Measure (AteCube K))) (Q a)
      (nonlinearDensity p θ u v (Definitions.GeneralPairedBump m hm B hB a))) :
    ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (Phat : Measure ((AteCube K × Bool) × Bool))))
      ((PMF.uniformOfFintype (Fin m → Bool)).toMeasure.bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure ((AteCube K × Bool) × Bool)))))) ≤
      ENNReal.ofReal (Real.exp 1*(n : ℝ)^2/(2*(m : ℝ))) := by
  let μ := binaryReference (PX : Measure (AteCube K))
  let : SigmaFinite μ := by dsimp only [μ,binaryReference];infer_instance
  let f := fun o : (AteCube K × Bool) × Bool => o.1.1
  let d := densityProfile p θ u v
  have hD := profile_bounds PX Phat p hp hX l U r θ u v hl hθ hBox hu hv
  have hpBalance : ∀ j,(∫ o in f ⁻¹' B j,p o ∂μ)=((2*m : ℕ) : ℝ)⁻¹*(∫ o,p o ∂μ) := by
    intro j
    rw [anchor_cell_integral PX Phat p hp hX (B j),hMass,GeneralUpperBiasComponents.represented_density_mass μ Phat p hp,mul_one]
  have hdBalance : ∀ i,(∫ o in f ⁻¹' B (i,true),d o ∂μ)=∫ o in f ⁻¹' B (i,false),d o ∂μ := by
    intro i
    rw [profile_cell_integral_zero PX p θ u v hD.1,profile_cell_integral_zero PX p θ u v hD.1]
  have hq : ∀ a,RepresentsDensity μ (Q a) (fun o => p o+Definitions.GeneralPairedBump m hm B hB a (f o)*d o) := by
    intro a
    have hEq : nonlinearDensity p θ u v (Definitions.GeneralPairedBump m hm B hB a)=
        (fun o => p o+Definitions.GeneralPairedBump m hm B hB a (f o)*d o) := funext (density_as_profile p θ u v _)
    rw [← hEq]
    exact hQ a
  have hf : Measurable f := measurable_fst.comp measurable_fst
  obtain ⟨hP',hQ',hPart,hCell,hLoc,hCenter,hJoint,hChi,hMass'⟩ := Case1HellingerComponents.paired_population_payload
    μ Phat Q p d hp hm hm2 B hB f hf hD.1 hpBalance hdBalance hq l hl (hBox.mono fun o ho => ho.1) hD.2
  exact single_population_bound μ Phat Q _ _ _ n hm hsize hP' hQ' (fun _ => hPart) (fun _ => hCell)
    (fun _ => hLoc) (fun _ => hCenter) (fun _ => hJoint) hChi hMass'

/-- Assume [the numerical bounds `1 ≤ K`](hyp:hK); [the equality `↑PX = ateCubeReference K`](hyp:hU); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference ↑PX) Phat p`)](hyp:hp); [the prescribed covariate marginal and a constant scalar slope with a measurable baseline whose integrable binary residual has zero conditional mean given treatment and covariates (`PlmLawCondition PX Phat`)](hyp:hPLM); [the numerical bounds `0 < l ∧ l ≤ U ∧ ∀ᵐ (o : (AteCube K × Bool) × Bool) ∂binaryReference ↑PX, l ≤ p o ∧ p o ≤ U`](hyp:hBox); [positivity of `r`](hyp:hr). Then [One original scalar slope before every partition and radius gives genuine paired PLM alternatives with the original fitted class and exact actual ECC separation](goal). -/
lemma original_paired_family (K : ℕ) (hK : 1 ≤ K)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K))=ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p) (hPLM : PlmLawCondition PX Phat)
    (l U r : ℝ) (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hr : 0 < r) :
    0 < parameterCap l r ∧ ∃ θ : ℝ,|θ| < 1 ∧ ∀ k : ℕ,
      ∃ B : Fin (2^k) × Bool → Set (AteCube K),∃ hB : Definitions.IsPairedPartition B,
        (∀ j,(PX : Measure (AteCube K)).real (B j)=((2*(2^k) : ℕ) : ℝ)⁻¹) ∧
        ∀ u v : ℝ,|u| ≤ parameterCap l r → |v| ≤ parameterCap l r →
        ∀ εg εq : ℝ≥0,|u|/2 ≤ (εg : ℝ) → |v|/2 ≤ (εq : ℝ) →
          ∃ Q : (Fin (2^k) → Bool) → ProbabilityMeasure ((AteCube K × Bool) × Bool),∀ a,
            RepresentsDensity (binaryReference (PX : Measure (AteCube K))) (Q a)
              (nonlinearDensity p θ u v (Definitions.GeneralPairedBump (2^k) (by positivity) B hB a)) ∧
            (Q a).map (measurable_fst.comp measurable_fst).aemeasurable=PX ∧
            Q a ∈ plmNeighborhoodClass PX Phat εg εq ∩
              applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) ∧
            Definitions.PlmEccTarget PX (Q a)-Definitions.PlmEccTarget PX Phat=
              u*v*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
  classical
  obtain ⟨hCap,θ,hθ,hFactor,hAll⟩ := original_balanced_fitted_family PX Phat p hp hPLM l U r hBox hr
  refine ⟨hCap,θ,hθ,?_⟩
  intro k
  obtain ⟨B,hB,hMass,hBal⟩ := balanced_partition K hK PX hU Phat p hp hPLM.1 k
  refine ⟨B,hB,hMass,?_⟩
  intro u v hu hv εg εq hεg hεq
  have hExists : ∀ a : Fin (2^k) → Bool,∃ P : ProbabilityMeasure ((AteCube K × Bool) × Bool),
      RepresentsDensity (binaryReference (PX : Measure (AteCube K))) P (nonlinearDensity p θ u v (Definitions.GeneralPairedBump (2^k) (by positivity) B hB a)) ∧
      P.map (measurable_fst.comp measurable_fst).aemeasurable=PX ∧
      P ∈ plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) ∧
      Definitions.PlmEccTarget PX P-Definitions.PlmEccTarget PX Phat=u*v*(∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))) := by
    intro a
    exact hAll u v hu hv εg εq hεg hεq _ (PairedBumpComponents.bump_measurable _ B hB a)
      (ae_of_all _ fun x => PairedBumpComponents.bump_square_one _ B hB a x) (hBal a)
  choose Q hQ using hExists
  exact ⟨Q,hQ⟩


/-- With [the strict bound `ξ < 1`](hyp:hξ); [for every `(i : I)`, the equality `↑(R i) = Measure.pi fun x => ↑↑(family i)`](hyp:hLaw); [for every `(f : { f // Measurable f })`, the bound `1 - ξ < (⨆ i, ↑(R i) {x | s ≤ |↑f x - T ↑(family i)|}).toReal`](hyp:hTail), [An embedded full-IID subexperiment with strict tail slack bounds the original single-sample minimax quantile over all measurable estimators](goal). -/
lemma single_quantile_ge_of_subexperiment {E I : Type*} [MeasurableSpace E]
    (T : ProbabilityMeasure E → ℝ) (n : ℕ) (ξ s : ℝ) (hξ : ξ < 1)
    (C : Set (ProbabilityMeasure E)) (family : I → C)
    (R : I → ProbabilityMeasure (Fin n → E))
    (hLaw : ∀ i,(R i : Measure (Fin n → E))=Measure.pi (fun _ : Fin n => ((family i).val : Measure E)))
    (hTail : ∀ f : {f : (Fin n → E) → ℝ // Measurable f},1-ξ <
      (⨆ i,(R i : Measure (Fin n → E)) {x | s ≤ |f.val x-T (family i).val|}).toReal) :
    ENNReal.ofReal s ≤ singleSampleQuantileRisk T n ξ C := by
  apply le_iInf
  intro f
  have hQ := QuantileComponents.worst_quantile_ge_of_strict_tail R (fun i => T (family i).val) f.val f.property ξ s hξ (hTail f)
  apply hQ.trans
  apply iSup_le
  intro i
  change ENNReal.ofReal (absoluteErrorQuantile (R i : Measure (Fin n → E)) f.val (T (family i).val) ξ) ≤ _
  rw [hLaw i]
  exact le_iSup_of_le (family i) le_rfl

/-- Assume [the quantitative bound `ξ < 1`](hyp:hξ), and [every observation measure in the family is a probability measure](hyp:hP), and [the quantified identities and implications `∀ i,P i=Measure.pi (fun _ : Fin n => ((family i).val : Measure E))`](hyp:hLaw), and [the quantitative bound `T (family i₀).val ≤ a`](hyp:hNull), and [measurability of the set `{i | a+2*s ≤ T (family i).val}`](hyp:hG), and [the quantitative bound `μ {i | a+2*s ≤ T (family i).val}=1`](hyp:hMass), and [the quantitative bound `Causalean.Stat.Minimax.hellingerSqMeasure (P i₀) (μ.bind P) ≤ δ`](hyp:hH), and [the quantitative bound `δ < 2`](hyp:hδ), and [the quantitative bound `1-ξ < (1-Real.sqrt (δ*(1-δ/4)))/2`](hyp:hSlack). Then [The actual point-null kernel testing theorem gives the original single-sample minimax quantile bound on the same candidate class](goal).

The conclusion in notation is `ENNReal.ofReal s ≤ singleSampleQuantileRisk T n ξ C`. -/
lemma single_quantile_ge_of_point_null {E I : Type*} [MeasurableSpace E] [MeasurableSpace I]
    (T : ProbabilityMeasure E → ℝ) (n : ℕ) (ξ s a δ : ℝ) (hξ : ξ < 1)
    (C : Set (ProbabilityMeasure E)) (family : I → C)
    (P : Kernel I (Fin n → E)) (hP : ∀ i,IsProbabilityMeasure (P i))
    (hLaw : ∀ i,P i=Measure.pi (fun _ : Fin n => ((family i).val : Measure E)))
    (μ : Measure I) [IsProbabilityMeasure μ] (i₀ : I)
    (hNull : T (family i₀).val ≤ a) (hG : MeasurableSet {i | a+2*s ≤ T (family i).val})
    (hMass : μ {i | a+2*s ≤ T (family i).val}=1)
    (hH : Causalean.Stat.Minimax.hellingerSqMeasure (P i₀) (μ.bind P) ≤ δ)
    (hδ : δ < 2) (hSlack : 1-ξ < (1-Real.sqrt (δ*(1-δ/4)))/2) :
    ENNReal.ofReal s ≤ singleSampleQuantileRisk T n ξ C := by
  let R : I → ProbabilityMeasure (Fin n → E) := fun i => ⟨P i,hP i⟩
  apply single_quantile_ge_of_subexperiment T n ξ s hξ C family R hLaw
  intro f
  have hB := TestingComponents.point_null_worst_error_ge P hP (fun i => T (family i).val) μ i₀ a s δ
    f.property hNull hG hMass hH hδ
  change (1-Real.sqrt (δ*(1-δ/4)))/2 ≤
    (⨆ i,(P i) {x | s ≤ |f.val x-T (family i).val|}).toReal at hB
  exact hSlack.trans_le hB

/-- Assume [`ξ` is strictly less than `1`](hyp:hξ); [`Phat` belongs to `C`](hyp:hBase); [for every `a`, `Q a` belongs to `C`](hyp:hQ); [for every `a`, `T Phat+2*s` is at most `T (Q a)`](hyp:hSep); [`Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi (fun _ : Fin n => (Phat : Measure E))) ((PMF.uniformOfFintype A).toMeasure.bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure E))))` is at most `δ`](hyp:hH); [`δ` is strictly less than `2`](hyp:hδ); [`1-ξ` is strictly less than `(1-Real.sqrt (δ*(1-δ/4)))/2`](hyp:hSlack). Then [A genuine finite uniform mixture and actual candidate target separation yield the full original single-sample quantile lower bound without assuming an attained worst case](goal). -/
lemma finite_mixture_quantile_bound {E A : Type*} [MeasurableSpace E] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (T : ProbabilityMeasure E → ℝ) (n : ℕ) (ξ s δ : ℝ) (hξ : ξ < 1)
    (C : Set (ProbabilityMeasure E)) (Phat : ProbabilityMeasure E) (hBase : Phat ∈ C)
    (Q : A → ProbabilityMeasure E) (hQ : ∀ a,Q a ∈ C)
    (hSep : ∀ a,T Phat+2*s ≤ T (Q a))
    (hH : Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n => (Phat : Measure E)))
      ((PMF.uniformOfFintype A).toMeasure.bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure E)))) ≤ δ)
    (hδ : δ < 2) (hSlack : 1-ξ < (1-Real.sqrt (δ*(1-δ/4)))/2) :
    ENNReal.ofReal s ≤ singleSampleQuantileRisk T n ξ C := by
  classical
  let : MeasurableSpace (Option A) := ⊤
  let family : Option A → C := fun i => match i with
    | none => ⟨Phat,hBase⟩
    | some a => ⟨Q a,hQ a⟩
  let P : Kernel (Option A) (Fin n → E) := ⟨fun i => Measure.pi (fun _ : Fin n => ((family i).val : Measure E)),measurable_of_countable _⟩
  have hP (i : Option A) : IsProbabilityMeasure (P i) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => ((family i).val : Measure E)))
    infer_instance
  have hSome : Measurable (Option.some : A → Option A) := measurable_of_countable _
  let ρ : ProbabilityMeasure A := ⟨(PMF.uniformOfFintype A).toMeasure,by infer_instance⟩
  let prior : ProbabilityMeasure (Option A) := ρ.map hSome.aemeasurable
  have hG : MeasurableSet {i : Option A | T Phat+2*s ≤ T (family i).val} := (Set.toFinite _).measurableSet
  have hMass : (prior : Measure (Option A)) {i | T Phat+2*s ≤ T (family i).val}=1 := by
    rw [ProbabilityMeasure.map_apply' ρ hSome.aemeasurable hG]
    have hSet : Option.some ⁻¹' {i : Option A | T Phat+2*s ≤ T (family i).val}=Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      exact hSep a
    rw [hSet,measure_univ]
  have hBind : (prior : Measure (Option A)).bind P=
      (PMF.uniformOfFintype A).toMeasure.bind (fun a => Measure.pi (fun _ : Fin n => (Q a : Measure E))) := by
    change Measure.join (Measure.map P (Measure.map Option.some (ρ : Measure A)))=_
    rw [Measure.map_map P.measurable hSome]
    rfl
  have hH' : Causalean.Stat.Minimax.hellingerSqMeasure (P none) ((prior : Measure (Option A)).bind P) ≤ δ := by
    rw [hBind]
    exact hH
  exact single_quantile_ge_of_point_null T n ξ s (T Phat) δ hξ C family P hP (fun _ => rfl)
    (prior : Measure (Option A)) none le_rfl hG hMass hH' hδ hSlack


/-- With [`p` represents the density of `Phat` relative to `(binaryReference (PX : Measure (AteCube K)))`](hyp:hp); [the actual covariate law equaling PX and existence of a law-specific scalar slope and measurable baseline whose binary-outcome residual is integrable and has conditional expectation zero given covariates and treatment](hyp:hPLM); [`l` is positive and `l` is at most `U` and for almost every `o ∂binaryReference (PX : Measure (AteCube K))`, `l` is at most `p o` and `p o` is at most `U`](hyp:hBox); [the nonnegative radiuss `εg εq`](hyp:εg,εq), [The represented PLM anchor lies in the intersection of its fitted nuisance neighborhood and the original density neighborhood for every supplied pair of nonnegative nuisance radii, including zero](goal).

The original represented PLM anchor belongs to every original fitted and local density neighborhood,including zero nuisance radii. -/
lemma anchor_in_class {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K)) (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ) (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p)
    (hPLM : PlmLawCondition PX Phat) (l U r : ℝ)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (εg εq : ℝ≥0) :
    Phat ∈ plmNeighborhoodClass PX Phat εg εq ∩
      applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U) := by
  refine ⟨⟨hPLM,?_,?_⟩,⟨p,hp,True.intro,?_,?_⟩⟩
  · simp [l2Error]
  · simp [l2Error]
  · change eLpNorm (fun o => p o-p o) ⊤ _ ≤ _
    simp only [sub_self]
    change eLpNorm (0 : ((AteCube K × Bool) × Bool) → ℝ) ⊤ _ ≤ _
    rw [eLpNorm_zero]
    exact bot_le
  · filter_upwards [hBox.2.2] with o ho
    exact ⟨by linarith [ho.1,hBox.1],by linarith [ho.2,hBox.1,hBox.2.1]⟩

/-- Assume [the numerical bounds `1 ≤ K`](hyp:hK); [the equality `↑PX = ateCubeReference K`](hyp:hU); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (binaryReference ↑PX) Phat p`)](hyp:hp); [the prescribed covariate marginal and a constant scalar slope with a measurable baseline whose integrable binary residual has zero conditional mean given treatment and covariates (`PlmLawCondition PX Phat`)](hyp:hPLM); [the numerical bounds `0 < l ∧ l ≤ U ∧ ∀ᵐ (o : (AteCube K × Bool) × Bool) ∂binaryReference ↑PX, l ≤ p o ∧ p o ≤ U`](hyp:hBox); [positivity of `r`](hyp:hr); [the numerical bounds `1 / 2 < ξ ∧ ξ < 1`](hyp:hξ); [positivity of `n`](hyp:hn); [the nonnegative real parameter `εg`](hyp:εg,εq); [the numerical bounds `↑εg ≤ PlmNonlinearComponents.parameterCap l r`](hyp:hεg); [the numerical bounds `↑εq ≤ PlmNonlinearComponents.parameterCap l r`](hyp:hεq). Then [Proves the original PLM product-error lower bound on the exact candidate class for every positive sample count and all admitted small radii,without a nuisance floor](goal).

In notation: `ENNReal.ofReal ((∫ (x : AteCube K), binaryPropensity p x * (1 - binaryPropensity p x) ∂↑PX) / 2 * (↑εg * ↑εq)) ≤ singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass (binaryReference ↑PX) (fun x => True) p r (l / 2) (2 * U))`. -/
lemma product_lower_bound (K : ℕ) (hK : 1 ≤ K)
    (PX : ProbabilityMeasure (AteCube K)) (hU : (PX : Measure (AteCube K))=ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p) (hPLM : PlmLawCondition PX Phat)
    (l U r ξ : ℝ) (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U)
    (hr : 0 < r) (hξ : 1/2 < ξ ∧ ξ < 1) (n : ℕ) (hn : 0 < n) (εg εq : ℝ≥0)
    (hεg : (εg : ℝ) ≤ parameterCap l r) (hεq : (εq : ℝ) ≤ parameterCap l r) :
    ENNReal.ofReal (((∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K)))/2)*
      ((εg : ℝ)*(εq : ℝ))) ≤
    singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
      (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U)) := by
  classical
  let δ : ℝ := (2*ξ-1)^2/4
  have hδ := RateArithmeticComponents.testing_budget_range ξ hξ
  have hδ0 : 0 < δ := hδ.1
  let k : ℕ := ⌈Real.logb 2 (max (2*(n : ℝ)) (2*Real.exp 1*(n : ℝ)^2/δ))⌉₊
  let m := 2^k
  have hM : (Definitions.TestingParameters n hn ξ hξ).2.1=m := rfl
  have hSize := Case1HellingerComponents.testing_size_bounds n hn ξ hξ
  rw [hM] at hSize
  have hm : 0 < m := by dsimp only [m];positivity
  obtain ⟨_hCap,θ,hθ,hAll⟩ := original_paired_family K hK PX hU Phat p hp hPLM l U r hBox hr
  obtain ⟨B,hB,hMass,hFam⟩ := hAll k
  have hu : |(εg : ℝ)| ≤ parameterCap l r := by simpa only [abs_of_nonneg εg.coe_nonneg] using hεg
  have hv : |(εq : ℝ)| ≤ parameterCap l r := by simpa only [abs_of_nonneg εq.coe_nonneg] using hεq
  obtain ⟨Q,hQ⟩ := hFam (εg : ℝ) (εq : ℝ) hu hv εg εq
    (by rw [abs_of_nonneg εg.coe_nonneg];nlinarith [εg.coe_nonneg])
    (by rw [abs_of_nonneg εq.coe_nonneg];nlinarith [εq.coe_nonneg])
  have hHell := paired_plm_hellinger PX Phat p hp hPLM.1 l U r θ (εg : ℝ) (εq : ℝ) hBox.1 hθ.le hBox.2.2 hu hv
    B hB hMass hm hSize.2.1 n (by omega) Q (fun a => (hQ a).1)
  have hCoarse : Real.exp 1*(n : ℝ)^2/(2*(m : ℝ)) ≤ 2*Real.exp 1*(n : ℝ)^2/(m : ℝ) := by
    calc
      _ = (1/4)*(2*Real.exp 1*(n : ℝ)^2/(m : ℝ)) := by ring
      _ ≤ 1*(2*Real.exp 1*(n : ℝ)^2/(m : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := one_mul _
  have hH := (ENNReal.ofReal_le_ofReal_iff hδ0.le).mp (hHell.trans (ENNReal.ofReal_le_ofReal (hCoarse.trans hSize.2.2.2)))
  let S := ∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))
  let s := (S/2)*((εg : ℝ)*(εq : ℝ))
  have hSep : ∀ a,Definitions.PlmEccTarget PX Phat+2*s ≤ Definitions.PlmEccTarget PX (Q a) := by
    intro a
    have h := (hQ a).2.2.2
    change Definitions.PlmEccTarget PX (Q a)-Definitions.PlmEccTarget PX Phat=(εg : ℝ)*(εq : ℝ)*S at h
    dsimp only [s]
    nlinarith [h]
  have hSlack : 1-ξ < (1-Real.sqrt (δ*(1-δ/4)))/2 := by
    simpa only [Definitions.TestingQuantileSlack,δ] using testing_quantile_slack_strict ξ hξ
  exact finite_mixture_quantile_bound (Definitions.PlmEccTarget PX) n ξ s δ hξ.2 _ Phat
    (anchor_in_class PX Phat p hp hPLM l U r hBox εg εq) Q (fun a => (hQ a).2.2.1) hSep hH (by change (2*ξ-1)^2/4 < 2;linarith [hδ.2]) hSlack


/-- Assume [the identity `(PX : Measure (AteCube K))=ateCubeReference K`](hyp:hU), and [the density representation `RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p`](hyp:hp), and [the prescribed covariate marginal and an integrable partially linear residual with constant slope and conditional mean zero (`PlmLawCondition PX Phat`)](hyp:hPLM), and [dimension at least one and confidence level strictly between one half and one (`Assumptions.PlmDimensionQuantile K ξ`)](hyp:hpar), and [a margin strictly between zero and one half bounding both anchor PLM nuisance probabilities at every covariate (`Assumptions.PlmAnchorOverlap PX Phat c`)](hyp:hOverlap), and [positivity `0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U`](hyp:hBox), and [positivity `0 < r`](hyp:hr). Then [Original source inputs give a positive product-rate constant and common radius ceiling before all positive sample counts and all nuisance radii](goal).

The conclusion in notation is `∃ ε₀ C, 0 < ε₀ ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (εg εq : NNReal), ↑εg ≤ ε₀ → ↑εq ≤ ε₀ → ENNReal.ofReal (C * (↑εg * ↑εq)) ≤ singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass (binaryReference ↑PX) (fun x => True) p r (l / 2) (2 * U))`. -/
lemma original_product_rate (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K))=ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)) (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure (AteCube K))) Phat p) (hPLM : PlmLawCondition PX Phat)
    (c l U r ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hOverlap : Assumptions.PlmAnchorOverlap PX Phat c)
    (hBox : 0 < l ∧ l ≤ U ∧ ∀ᵐ o ∂binaryReference (PX : Measure (AteCube K)),l ≤ p o ∧ p o ≤ U) (hr : 0 < r) :
    ∃ ε₀ C : ℝ,0 < ε₀ ∧ 0 < C ∧ ∀ n : ℕ,0 < n → ∀ εg εq : ℝ≥0,
      (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C*((εg : ℝ)*(εq : ℝ))) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ
          (plmNeighborhoodClass PX Phat εg εq ∩
            applicationLawClass (binaryReference (PX : Measure (AteCube K))) (fun _ => True) p r (l/2) (2*U)) := by
  let S := ∫ x,binaryPropensity p x*(1-binaryPropensity p x) ∂(PX : Measure (AteCube K))
  have hS : 0 < S := (anchor_variance_positive PX Phat p hp hPLM c hOverlap).2
  refine ⟨parameterCap l r,S/2,parameter_cap_positive l r hBox.1 hr,half_pos hS,?_⟩
  intro n hn εg εq hεg hεq
  exact product_lower_bound K hpar.1 PX hU Phat p hp hPLM l U r ξ hBox hr hpar.2 n hn εg εq hεg hεq

end Papers.GeneralFunctional.PlmProductComponents
