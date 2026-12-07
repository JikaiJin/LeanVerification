module
public import Papers.GeneralFunctional.AteTargetRegularityComponents
public import Papers.GeneralFunctional.AteFirstDerivativeChangeComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteTargetHessianComponents
open AteFirstDerivativeChangeComponents

/-- With [strict positivity of `l`](hyp:hl); [the bound `l ≤ m`](hyp:hm); [the bound `l ≤ v`](hyp:hv); [the bound `|m| ≤ B`](hyp:hmB); [the bound `|v| ≤ B`](hyp:hvB); [the bound `|v - m| ≤ δ`](hyp:hDiff), [Bounds reciprocal cube changes between positive bounded denominators by the size of their displacement](goal). -/
lemma reciprocal_cube_change_bound (m v l B δ : ℝ) (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hmB : |m| ≤ B) (hvB : |v| ≤ B) (hDiff : |v-m| ≤ δ) :
    |1/v^3-1/m^3| ≤ 3*B^2*δ/l^6 := by
  have hmPos : 0 < m := hl.trans_le hm
  have hvPos : 0 < v := hl.trans_le hv
  have hB : 0 ≤ B := (abs_nonneg _).trans hmB
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hDiff
  have hDen : l^6 ≤ m^3*v^3 := by
    have hh := mul_le_mul (pow_le_pow_left₀ hl.le hm 3) (pow_le_pow_left₀ hl.le hv 3)
      (by positivity : 0 ≤ l^3) (by positivity : 0 ≤ m^3)
    nlinarith
  have hEq : 1/v^3-1/m^3=(m-v)*(m^2+m*v+v^2)/(m^3*v^3) := by field_simp;ring
  have hm2 : |m^2| ≤ B^2 := by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg m) hmB 2
  have hv2 : |v^2| ≤ B^2 := by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg v) hvB 2
  have hmv : |m*v| ≤ B^2 := by
    rw [abs_mul]
    exact (mul_le_mul hmB hvB (abs_nonneg _) hB).trans_eq (by ring)
  have hSum : |m^2+m*v+v^2| ≤ 3*B^2 := by
    calc
      _ ≤ |m^2+m*v|+|v^2| := abs_add_le _ _
      _ ≤ (|m^2|+|m*v|)+|v^2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (B^2+B^2)+B^2 := add_le_add (add_le_add hm2 hmv) hv2
      _ = _ := by ring
  have hNum : |(m-v)*(m^2+m*v+v^2)| ≤ δ*(3*B^2) := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul hDiff hSum (abs_nonneg _) hδ
  calc
    |1/v^3-1/m^3| = |(m-v)*(m^2+m*v+v^2)|/(m^3*v^3) := by
      rw [hEq,abs_div,abs_of_pos (by positivity : 0 < m^3*v^3)]
    _ ≤ δ*(3*B^2)/(m^3*v^3) := div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ δ*(3*B^2)/l^6 := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = _ := by ring

/-- Assume [positivity `0 < l`](hyp:hl), and [the quantitative bound `l ≤ m`](hyp:hm), and [the quantitative bound `l ≤ v`](hyp:hv), and [the quantitative bound `|n| ≤ B`](hyp:hn), and [the quantitative bound `|m| ≤ B`](hyp:hmB), and [the quantitative bound `|v| ≤ B`](hyp:hvB), and [the quantitative bound `|u-n| ≤ δ`](hyp:hNdiff), and [the quantitative bound `|v-m| ≤ δ`](hyp:hMdiff). Then [Bounds changes of a numerator divided by a denominator cube using separate numerator and denominator displacements](goal).

The conclusion in notation is `|u / v ^ 3 - n / m ^ 3| ≤ (1 / l ^ 3 + 3 * B ^ 3 / l ^ 6) * δ`. -/
lemma numerator_over_cube_change_bound (n u m v l B δ : ℝ)
    (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hn : |n| ≤ B) (hmB : |m| ≤ B) (hvB : |v| ≤ B)
    (hNdiff : |u-n| ≤ δ) (hMdiff : |v-m| ≤ δ) :
    |u/v^3-n/m^3| ≤ (1/l^3+3*B^3/l^6)*δ := by
  have hvPos : 0 < v := hl.trans_le hv
  have hB : 0 ≤ B := (abs_nonneg _).trans hn
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hNdiff
  have hInv := reciprocal_cube_change_bound m v l B δ hl hm hv hmB hvB hMdiff
  have hOne : |(u-n)/v^3| ≤ δ/l^3 := by
    rw [abs_div,abs_pow,abs_of_pos hvPos]
    exact (div_le_div_of_nonneg_right hNdiff (by positivity : 0 ≤ v^3)).trans
      (div_le_div_of_nonneg_left hδ (by positivity) (pow_le_pow_left₀ hl.le hv 3))
  have hTwo : |n*(1/v^3-1/m^3)| ≤ B*(3*B^2*δ/l^6) := by
    rw [abs_mul]
    exact mul_le_mul hn hInv (abs_nonneg _) hB
  have hEq : u/v^3-n/m^3=(u-n)/v^3+n*(1/v^3-1/m^3) := by ring
  calc
    |u/v^3-n/m^3| ≤ |(u-n)/v^3|+|n*(1/v^3-1/m^3)| := by rw [hEq];exact abs_add_le _ _
    _ ≤ δ/l^3+B*(3*B^2*δ/l^6) := add_le_add hOne hTwo
    _ = _ := by ring

/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `l ≤ m`](hyp:hm); [the numerical bounds `l ≤ v`](hyp:hv); [the numerical bounds `|n| ≤ B`](hyp:hn); [the numerical bounds `|m| ≤ B`](hyp:hmB); [the numerical bounds `|v| ≤ B`](hyp:hvB); [the numerical bounds `|ad| ≤ D`](hyp:had); [the numerical bounds `|bd| ≤ D`](hyp:hbd); [the numerical bounds `|ae| ≤ E`](hyp:hae); [the numerical bounds `|be| ≤ E`](hyp:hbe); [the numerical bounds `|u - n| ≤ δ`](hyp:hNdiff); [the numerical bounds `|v - m| ≤ δ`](hyp:hMdiff). Then [Bounds the mixed affine ratio derivative change with independent direction caps and a base-only coefficient constant](goal).

In notation: `|(2 * u * bd * be - ad * v * be - ae * v * bd) / v ^ 3 - (2 * n * bd * be - ad * m * be - ae * m * bd) / m ^ 3| ≤ (2 / l ^ 3 + 6 * B ^ 3 / l ^ 6 + 4 * B / l ^ 4) * D * E * δ`. -/
lemma mixed_ratio_change_bound (n u m v ad bd ae be l B D E δ : ℝ)
    (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hn : |n| ≤ B) (hmB : |m| ≤ B) (hvB : |v| ≤ B)
    (had : |ad| ≤ D) (hbd : |bd| ≤ D) (hae : |ae| ≤ E) (hbe : |be| ≤ E)
    (hNdiff : |u-n| ≤ δ) (hMdiff : |v-m| ≤ δ) :
    |(2*u*bd*be-ad*v*be-ae*v*bd)/v^3-(2*n*bd*be-ad*m*be-ae*m*bd)/m^3| ≤
      (2/l^3+6*B^3/l^6+4*B/l^4)*D*E*δ := by
  have hmPos : 0 < m := hl.trans_le hm
  have hvPos : 0 < v := hl.trans_le hv
  have hD : 0 ≤ D := (abs_nonneg _).trans had
  have hE : 0 ≤ E := (abs_nonneg _).trans hae
  have hCube := numerator_over_cube_change_bound n u m v l B δ hl hm hv hn hmB hvB hNdiff hMdiff
  have hSquare := reciprocal_square_change_bound m v l B δ hl hm hv hmB hvB hMdiff
  have hC : |2*bd*be| ≤ 2*(D*E) := by
    calc
      |2*bd*be| = 2*(|bd| * |be|) := by rw [abs_mul,abs_mul];norm_num [mul_assoc]
      _ ≤ 2*(D*E) := mul_le_mul_of_nonneg_left (mul_le_mul hbd hbe (abs_nonneg _) hD) (by norm_num)
  have hA : |ad*be+ae*bd| ≤ 2*(D*E) := by
    calc
      _ ≤ |ad*be|+|ae*bd| := abs_add_le _ _
      _ = |ad| * |be|+|ae| * |bd| := by rw [abs_mul,abs_mul]
      _ ≤ D*E+E*D := add_le_add (mul_le_mul had hbe (abs_nonneg _) hD) (mul_le_mul hae hbd (abs_nonneg _) hE)
      _ = _ := by ring
  have hOne : |(2*bd*be)*(u/v^3-n/m^3)| ≤ (2*(D*E))*((1/l^3+3*B^3/l^6)*δ) := by
    rw [abs_mul]
    exact mul_le_mul hC hCube (abs_nonneg _) (by positivity)
  have hTwo : |(ad*be+ae*bd)*(1/v^2-1/m^2)| ≤ (2*(D*E))*(2*B*δ/l^4) := by
    rw [abs_mul]
    exact mul_le_mul hA hSquare (abs_nonneg _) (by positivity)
  have hEq : (2*u*bd*be-ad*v*be-ae*v*bd)/v^3-(2*n*bd*be-ad*m*be-ae*m*bd)/m^3=
      (2*bd*be)*(u/v^3-n/m^3)-(ad*be+ae*bd)*(1/v^2-1/m^2) := by
    field_simp
    ring
  calc
    _ ≤ |(2*bd*be)*(u/v^3-n/m^3)|+|(ad*be+ae*bd)*(1/v^2-1/m^2)| := by rw [hEq];exact abs_sub _ _
    _ ≤ (2*(D*E))*((1/l^3+3*B^3/l^6)*δ)+(2*(D*E))*(2*B*δ/l^4) := add_le_add hOne hTwo
    _ = _ := by ring


/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `l ≤ m`](hyp:hm); [the numerical bounds `|n| ≤ B`](hyp:hn); [the numerical bounds `|m| ≤ B`](hyp:hmB); [the numerical bounds `|q| ≤ B`](hyp:hq); [the numerical bounds `|ad| ≤ D`](hyp:had); [the numerical bounds `|bd| ≤ D`](hyp:hbd); [the numerical bounds `|ae| ≤ E`](hyp:hae); [the numerical bounds `|be| ≤ E`](hyp:hbe); [the numerical bounds `|kd| ≤ D`](hyp:hkd); [the numerical bounds `|ke| ≤ E`](hyp:hke). Then [Bounds the weighted mixed derivative by the product of two independent direction caps while retaining both cross terms](goal).

In notation: `|kd * ((ae * m - n * be) / m ^ 2) + ke * ((ad * m - n * bd) / m ^ 2) + q * ((2 * n * bd * be - ad * m * be - ae * m * bd) / m ^ 3)| ≤ (4 * B / l ^ 2 + 4 * B ^ 2 / l ^ 3) * D * E`. -/
lemma weighted_mixed_homogeneous_bound (n m ad bd ae be q kd ke B D E l : ℝ)
    (hl : 0 < l) (hm : l ≤ m) (hn : |n| ≤ B) (hmB : |m| ≤ B) (hq : |q| ≤ B)
    (had : |ad| ≤ D) (hbd : |bd| ≤ D) (hae : |ae| ≤ E) (hbe : |be| ≤ E)
    (hkd : |kd| ≤ D) (hke : |ke| ≤ E) :
    |kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)+
      q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| ≤ (4*B/l^2+4*B^2/l^3)*D*E := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hn
  have hD : 0 ≤ D := (abs_nonneg _).trans had
  have hE : 0 ≤ E := (abs_nonneg _).trans hae
  have hFe := AteUniformBoundsComponents.first_ratio_homogeneous_bound n m ae be B E l hl hm hn hmB hae hbe
  have hFd := AteUniformBoundsComponents.first_ratio_homogeneous_bound n m ad bd B D l hl hm hn hmB had hbd
  have hFde := AteUniformBoundsComponents.mixed_ratio_homogeneous_bound n m ad bd ae be B D E l hl hm hn hmB had hbd hae hbe
  have h1 : |kd*((ae*m-n*be)/m^2)| ≤ D*((2*B/l^2)*E) := by
    rw [abs_mul];exact mul_le_mul hkd hFe (abs_nonneg _) hD
  have h2 : |ke*((ad*m-n*bd)/m^2)| ≤ E*((2*B/l^2)*D) := by
    rw [abs_mul];exact mul_le_mul hke hFd (abs_nonneg _) hE
  have h3 : |q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| ≤ B*((4*B/l^3)*D*E) := by
    rw [abs_mul];exact mul_le_mul hq hFde (abs_nonneg _) hB
  calc
    _ ≤ |kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)|+
        |q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| := abs_add_le _ _
    _ ≤ (|kd*((ae*m-n*be)/m^2)|+|ke*((ad*m-n*bd)/m^2)|)+
        |q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (D*((2*B/l^2)*E)+E*((2*B/l^2)*D))+B*((4*B/l^3)*D*E) :=
      add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- Assume [`l` is positive](hyp:hl); [`l` is at most `m`](hyp:hm); [`l` is at most `v`](hyp:hv); [`|n|` is at most `B`](hyp:hn); [`|u|` is at most `B`](hyp:hu); [`|m|` is at most `B`](hyp:hmB); [`|v|` is at most `B`](hyp:hvB); [`|q|` is at most `B`](hyp:hq); [`|ad|` is at most `D`](hyp:had); [`|bd|` is at most `D`](hyp:hbd); [`|ae|` is at most `E`](hyp:hae); [`|be|` is at most `E`](hyp:hbe); [`|kd|` is at most `D`](hyp:hkd); [`|ke|` is at most `E`](hyp:hke); [`|u-n|` is at most `δ`](hyp:hNdiff); [`|v-m|` is at most `δ`](hyp:hMdiff); [`|w-q|` is at most `δ`](hyp:hQdiff). Then [Bounds changes of the weighted mixed derivative, including the changing target mass and both mixed cross terms](goal). -/
lemma weighted_mixed_change_bound (n u m v q w ad bd ae be kd ke l B D E δ : ℝ)
    (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hn : |n| ≤ B) (hu : |u| ≤ B) (hmB : |m| ≤ B) (hvB : |v| ≤ B) (hq : |q| ≤ B)
    (had : |ad| ≤ D) (hbd : |bd| ≤ D) (hae : |ae| ≤ E) (hbe : |be| ≤ E)
    (hkd : |kd| ≤ D) (hke : |ke| ≤ E)
    (hNdiff : |u-n| ≤ δ) (hMdiff : |v-m| ≤ δ) (hQdiff : |w-q| ≤ δ) :
    |(kd*((ae*v-u*be)/v^2)+ke*((ad*v-u*bd)/v^2)+w*((2*u*bd*be-ad*v*be-ae*v*bd)/v^3))-
      (kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)+q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3))| ≤
      (2*(2/l^2+2*B^2/l^4)+4*B/l^3+B*(2/l^3+6*B^3/l^6+4*B/l^4))*D*E*δ := by
  let K1 := 2/l^2+2*B^2/l^4
  let K2 := 2/l^3+6*B^3/l^6+4*B/l^4
  let Fe0 := (ae*m-n*be)/m^2
  let Fe1 := (ae*v-u*be)/v^2
  let Fd0 := (ad*m-n*bd)/m^2
  let Fd1 := (ad*v-u*bd)/v^2
  let Fm0 := (2*n*bd*be-ad*m*be-ae*m*bd)/m^3
  let Fm1 := (2*u*bd*be-ad*v*be-ae*v*bd)/v^3
  have hB : 0 ≤ B := (abs_nonneg _).trans hn
  have hD : 0 ≤ D := (abs_nonneg _).trans had
  have hE : 0 ≤ E := (abs_nonneg _).trans hae
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hQdiff
  have hFe : |Fe1-Fe0| ≤ K1*E*δ := first_ratio_change_bound n u m v ae be l B E δ hl hm hv hn hmB hvB hae hbe hNdiff hMdiff
  have hFd : |Fd1-Fd0| ≤ K1*D*δ := first_ratio_change_bound n u m v ad bd l B D δ hl hm hv hn hmB hvB had hbd hNdiff hMdiff
  have hFm : |Fm1-Fm0| ≤ K2*D*E*δ := mixed_ratio_change_bound n u m v ad bd ae be l B D E δ hl hm hv hn hmB hvB had hbd hae hbe hNdiff hMdiff
  have hFm1 : |Fm1| ≤ (4*B/l^3)*D*E :=
    AteUniformBoundsComponents.mixed_ratio_homogeneous_bound u v ad bd ae be B D E l hl hv hu hvB had hbd hae hbe
  have h1 : |kd*(Fe1-Fe0)| ≤ D*(K1*E*δ) := by
    rw [abs_mul];exact mul_le_mul hkd hFe (abs_nonneg _) hD
  have h2 : |ke*(Fd1-Fd0)| ≤ E*(K1*D*δ) := by
    rw [abs_mul];exact mul_le_mul hke hFd (abs_nonneg _) hE
  have h3 : |(w-q)*Fm1| ≤ δ*((4*B/l^3)*D*E) := by
    rw [abs_mul];exact mul_le_mul hQdiff hFm1 (abs_nonneg _) hδ
  have h4 : |q*(Fm1-Fm0)| ≤ B*(K2*D*E*δ) := by
    rw [abs_mul];exact mul_le_mul hq hFm (abs_nonneg _) hB
  have hEq : (kd*Fe1+ke*Fd1+w*Fm1)-(kd*Fe0+ke*Fd0+q*Fm0)=
      kd*(Fe1-Fe0)+ke*(Fd1-Fd0)+(w-q)*Fm1+q*(Fm1-Fm0) := by ring
  change |(kd*Fe1+ke*Fd1+w*Fm1)-(kd*Fe0+ke*Fd0+q*Fm0)| ≤ _
  rw [hEq]
  calc
    _ ≤ |kd*(Fe1-Fe0)+ke*(Fd1-Fd0)+(w-q)*Fm1|+|q*(Fm1-Fm0)| := abs_add_le _ _
    _ ≤ (|kd*(Fe1-Fe0)+ke*(Fd1-Fd0)|+|(w-q)*Fm1|)+|q*(Fm1-Fm0)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|kd*(Fe1-Fe0)|+|ke*(Fd1-Fd0)|)+|(w-q)*Fm1|)+|q*(Fm1-Fm0)| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ (D*(K1*E*δ)+E*(K1*D*δ))+δ*((4*B/l^3)*D*E)+B*(K2*D*E*δ) :=
      add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by dsimp only [K1,K2];ring

end Papers.GeneralFunctional.AteTargetHessianComponents
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteTargetHessianComponents
open AteTargetRegularityComponents AteTargetSliceComponents

/-- For [the function `p` with input and output type `(X × Bool) × Bool → ℝ`](hyp:p); [the function `q` with input and output type `X × Bool → ℝ`](hyp:q); [the pair of raw direction densities `d, e`](hyp:d,e); [the parameter `x` in `X`](hyp:x), [Defines the rational binary mixed-derivative integrand; agreement with the actual derivative is proved at nonzero arm masses](goal). -/
noncomputable def binaryTargetMixedIntegrand {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (d e : RawDirection (X × Bool) Bool) (x : X) : ℝ :=
  let n := fun b : Bool => p ((x,b),true)
  let m := fun b : Bool => p ((x,b),false)+p ((x,b),true)
  let ad := fun b : Bool => d.1 ((x,b),true)
  let bd := fun b : Bool => d.1 ((x,b),false)+d.1 ((x,b),true)
  let ae := fun b : Bool => e.1 ((x,b),true)
  let be := fun b : Bool => e.1 ((x,b),false)+e.1 ((x,b),true)
  let w := q (x,false)+q (x,true)
  let kd := d.2 (x,false)+d.2 (x,true)
  let ke := e.2 (x,false)+e.2 (x,true)
  let V := fun b : Bool =>
    kd*((ae b*m b-n b*be b)/(m b)^2)+ke*((ad b*m b-n b*bd b)/(m b)^2)+
    w*((2*n b*bd b*be b-ad b*m b*be b-ae b*m b*bd b)/(m b)^3)
  V true-V false

/-- With [for every `(b : Bool)`, nonvanishing of `p ((x, b), false) + p ((x, b), true)`](hyp:hM), [Identifies the actual raw slice mixed derivative with the explicit binary integrand when both arm masses are nonzero](goal). -/
lemma binary_target_slice_second_formula {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (d e : RawDirection (X × Bool) Bool) (x : X)
    (hM : ∀ b : Bool, p ((x,b),false)+p ((x,b),true) ≠ 0) :
    sliceTargetSecond binaryTargetSlice p q d e x=binaryTargetMixedIntegrand p q d e x := by
  change deriv (fun s => deriv (fun t => binaryTargetSlice x
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).2) 0) 0 = _
  simp_rw [binary_target_slice_two_parameter_curve]
  have hD := weighted_binary_ratio_partials
    (fun b => p ((x,b),true)) (fun b => p ((x,b),false)+p ((x,b),true))
    (fun b => d.1 ((x,b),true)) (fun b => d.1 ((x,b),false)+d.1 ((x,b),true))
    (fun b => e.1 ((x,b),true)) (fun b => e.1 ((x,b),false)+e.1 ((x,b),true))
    (q (x,false)+q (x,true)) (d.2 (x,false)+d.2 (x,true)) (e.2 (x,false)+e.2 (x,true))
    0 0 (by intro b;simpa only [zero_mul,add_zero] using hM b)
  simpa only [zero_mul,add_zero,binaryTargetMixedIntegrand] using hD.2.deriv

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [`Q` equals `trainingMarginal P`](hyp:hNoShift); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:he). Then [Separates uniform base density caps from the two original direction norm caps on a fixed covariate full-measure set](goal). -/
lemma binary_separate_target_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d e : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    let B := 1+8* |u|
    let D := 4*rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let E := 4*rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX, ∀ b : Bool,
      l ≤ p ((x,b),false)+p ((x,b),true) ∧ |p ((x,b),true)| ≤ B ∧
      |p ((x,b),false)+p ((x,b),true)| ≤ B ∧ |q (x,false)+q (x,true)| ≤ B ∧
      |d.1 ((x,b),true)| ≤ D ∧ |d.1 ((x,b),false)+d.1 ((x,b),true)| ≤ D ∧
      |e.1 ((x,b),true)| ≤ E ∧ |e.1 ((x,b),false)+e.1 ((x,b),true)| ≤ E ∧
      |d.2 (x,false)+d.2 (x,true)| ≤ D ∧ |e.2 (x,false)+e.2 (x,true)| ≤ E := by
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  let B := 1+8* |u|
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hBase := binary_base_slice_bounds μX l u hl model P Q p q hAd hNoShift
  have hD : ∀ᵐ x ∂μX, (∀ dy : Bool × Bool, |d.1 ((x,dy.1),dy.2)| ≤ Nd) ∧
      (∀ b : Bool, |d.2 (x,b)| ≤ Nd) := finite_direction_cell_bounds μX normG normK hG hK d hd
  have hE : ∀ᵐ x ∂μX, (∀ dy : Bool × Bool, |e.1 ((x,dy.1),dy.2)| ≤ Ne) ∧
      (∀ b : Bool, |e.2 (x,b)| ≤ Ne) := finite_direction_cell_bounds μX normG normK hG hK e he
  dsimp only
  filter_upwards [hBase,hD,hE] with x hx hdx hex
  intro b
  have hp0 := hx.1 (b,false)
  have hp1 := hx.1 (b,true)
  have hq0 := hx.2 false
  have hq1 := hx.2 true
  have hU := le_abs_self u
  have hP0 : 0 ≤ p ((x,b),false) := by linarith
  have hP1 : 0 ≤ p ((x,b),true) := by linarith
  have hQ0 : 0 ≤ q (x,false) := hl.le.trans hq0.1
  have hQ1 : 0 ≤ q (x,true) := hl.le.trans hq1.1
  refine ⟨by linarith,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg hP1]
    linarith [abs_nonneg u]
  · rw [abs_of_nonneg (add_nonneg hP0 hP1)]
    linarith [abs_nonneg u]
  · rw [abs_of_nonneg (add_nonneg hQ0 hQ1)]
    linarith [abs_nonneg u]
  · change |d.1 ((x,b),true)| ≤ 4*Nd
    linarith [hdx.1 (b,true)]
  · change |d.1 ((x,b),false)+d.1 ((x,b),true)| ≤ 4*Nd
    exact (abs_add_le _ _).trans (by linarith [hdx.1 (b,false),hdx.1 (b,true)])
  · change |e.1 ((x,b),true)| ≤ 4*Ne
    linarith [hex.1 (b,true)]
  · change |e.1 ((x,b),false)+e.1 ((x,b),true)| ≤ 4*Ne
    exact (abs_add_le _ _).trans (by linarith [hex.1 (b,false),hex.1 (b,true)])
  · change |d.2 (x,false)+d.2 (x,true)| ≤ 4*Nd
    exact (abs_add_le _ _).trans (by linarith [hdx.2 false,hdx.2 true])
  · change |e.2 (x,false)+e.2 (x,true)| ≤ 4*Ne
    exact (abs_add_le _ _).trans (by linarith [hex.2 false,hex.2 true])


/-- Assume [positivity `0 < l`](hyp:hl), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model armContrastMap γ binaryTargetSlice`)](hyp:hRep), and [the quantified identities and implications `∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1`](hyp:hNoShift), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q`)](hyp:hBase), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q d`)](hyp:hd), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q e`)](hyp:he), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q d e`)](hyp:hRect). Then [Proves absolute integrability and identifies the actual statistical target mixed derivative with the explicit reference integral](goal).

The conclusion in notation is `Integrable (AteTargetHessianComponents.binaryTargetMixedIntegrand p q d e) μX ∧ targetSecondRaw μX Measure.count Measure.count P Q (Definitions.CsTargetFunctional armContrastMap γ) d e = ∫ (x : X), AteTargetHessianComponents.binaryTargetMixedIntegrand p q d e x ∂μX`. -/
lemma binary_target_second_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ binaryTargetSlice)
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × Bool) Bool)
    (hd : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q d e) :
    Integrable (binaryTargetMixedIntegrand p q d e) μX ∧
      targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) P Q
        (Definitions.CsTargetFunctional armContrastMap γ) d e = ∫ x, binaryTargetMixedIntegrand p q d e x ∂μX := by
  have hDom := binary_slice_differentiation_under_integral μX l u hl model phat qhat normG normK hG hK r hNoShift
  have hCells := binary_base_slice_bounds μX l u hl model P Q p q hBase.1 (hNoShift (P,Q) hBase.1.1)
  have hEq : sliceTargetSecond binaryTargetSlice p q d e =ᵐ[μX] binaryTargetMixedIntegrand p q d e := by
    filter_upwards [hCells] with x hx
    apply binary_target_slice_second_formula p q d e x
    intro b
    have hf := (hx.1 (b,false)).1
    have ht := (hx.1 (b,true)).1
    have hPos : 0 < p ((x,b),false)+p ((x,b),true) := by linarith
    exact hPos.ne'
  obtain ⟨a,b,ha,hb,_hPr,B₀,B₁,B₂,_hB₀,_hB₁,hB₂,hMeas,hBounds⟩ := hDom P Q p q hBase d e hd he hRect
  have h0a : |(0 : ℝ)| ≤ a := by simpa using ha.le
  have h0b : |(0 : ℝ)| ≤ b := by simpa using hb.le
  have hM0 : AEStronglyMeasurable (sliceTargetSecond binaryTargetSlice p q d e) μX :=
    (hMeas 0 0 h0a h0b).2.2
  have hBound0 : ∀ᵐ x ∂μX, ‖sliceTargetSecond binaryTargetSlice p q d e x‖ ≤ B₂ x := by
    filter_upwards [hBounds] with x hx
    have h := (hx 0 0 h0a h0b).2.2.2.2
    change |sliceTargetSecond binaryTargetSlice p q d e x| ≤ B₂ x at h
    simpa only [Real.norm_eq_abs] using h
  have hI : Integrable (sliceTargetSecond binaryTargetSlice p q d e) μX := hB₂.mono' hM0 hBound0
  have hSecond := Case1GapComponents.target_second_as_slice_integral μX
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model
    phat qhat normG normK r armContrastMap γ binaryTargetSlice hRep hDom P Q p q d e hBase hd he hRect
  exact ⟨hI.congr hEq,hSecond.trans (integral_congr_ae hEq)⟩


/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [`Q` equals `trainingMarginal P`](hyp:hNoShift); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:he). Then [Bounds the actual binary mixed integrand by the product of the two original direction norms using base-only constants](goal). -/
lemma binary_target_mixed_integrand_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d e : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    let B := 1+8* |u|
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX, |binaryTargetMixedIntegrand p q d e x| ≤ (128*B/l^2+128*B^2/l^3)*Nd*Ne := by
  let B := 1+8* |u|
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hC := binary_separate_target_coefficients μX l u hl model P Q p q hAd hNoShift normG normK hG hK d e hd he
  filter_upwards [hC] with x hx
  let n := fun b : Bool => p ((x,b),true)
  let m := fun b : Bool => p ((x,b),false)+p ((x,b),true)
  let ad := fun b : Bool => d.1 ((x,b),true)
  let bd := fun b : Bool => d.1 ((x,b),false)+d.1 ((x,b),true)
  let ae := fun b : Bool => e.1 ((x,b),true)
  let be := fun b : Bool => e.1 ((x,b),false)+e.1 ((x,b),true)
  let w := q (x,false)+q (x,true)
  let kd := d.2 (x,false)+d.2 (x,true)
  let ke := e.2 (x,false)+e.2 (x,true)
  let V := fun b : Bool => kd*((ae b*m b-n b*be b)/(m b)^2)+ke*((ad b*m b-n b*bd b)/(m b)^2)+
    w*((2*n b*bd b*be b-ad b*m b*be b-ae b*m b*bd b)/(m b)^3)
  have hArm (b : Bool) : |V b| ≤ (4*B/l^2+4*B^2/l^3)*(4*Nd)*(4*Ne) := by
    obtain ⟨hmL,hnB,hmB,hwB,had,hbd,hae,hbe,hkd,hke⟩ := hx b
    exact AteTargetHessianComponents.weighted_mixed_homogeneous_bound (n b) (m b) (ad b) (bd b) (ae b) (be b)
      w kd ke B (4*Nd) (4*Ne) l hl hmL hnB hmB hwB had hbd hae hbe hkd hke
  change |V true-V false| ≤ (128*B/l^2+128*B^2/l^3)*Nd*Ne
  exact (abs_sub _ _).trans ((add_le_add (hArm true) (hArm false)).trans_eq (by ring))

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hNoShift); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK a`)](hyp:ha); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t)`)](hyp:hAt); [the equality `Qt = trainingMarginal Pt`](hyp:hNoShiftT). Then [Bounds the mixed integrand change between admitted affine endpoints for both signs of time and arbitrary raw null-set versions](goal).

In notation: `have B := 1 + 8 * |u|; have K1 := 2 / l ^ 2 + 2 * B ^ 2 / l ^ 4; have K2 := 2 / l ^ 3 + 6 * B ^ 3 / l ^ 6 + 4 * B / l ^ 4; have N := rawDirectionNorm μX Measure.count Measure.count normG normK a; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; ∀ᵐ (x : X) ∂μX, |AteTargetHessianComponents.binaryTargetMixedIntegrand (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e x - AteTargetHessianComponents.binaryTargetMixedIntegrand p q d e x| ≤ 128 * (2 * K1 + 4 * B / l ^ 3 + B * K2) * |t| * N * Nd * Ne`. -/
lemma binary_target_mixed_integrand_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (a d e : RawDirection (X × Bool) Bool)
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK a)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e)
    (Pt : ProbabilityMeasure ((X × Bool) × Bool)) (Qt : ProbabilityMeasure (X × Bool)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t))
    (hNoShiftT : Qt=trainingMarginal Pt) :
    let B := 1+8* |u|
    let K1 := 2/l^2+2*B^2/l^4
    let K2 := 2/l^3+6*B^3/l^6+4*B/l^4
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    ∀ᵐ x ∂μX,
      |binaryTargetMixedIntegrand (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e x-
        binaryTargetMixedIntegrand p q d e x| ≤
        (128*(2*K1+4*B/l^3+B*K2))* |t| * N*Nd*Ne := by
  let B := 1+8* |u|
  let K1 := 2/l^2+2*B^2/l^4
  let K2 := 2/l^3+6*B^3/l^6+4*B/l^4
  let C := 2*K1+4*B/l^3+B*K2
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  let δ := |t| * (4*N)
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hC0 := binary_separate_target_coefficients μX l u hl model P Q p q hAd hNoShift normG normK hG hK d e hd he
  have hCt := binary_separate_target_coefficients μX l u hl model Pt Qt pt qt hAt hNoShiftT normG normK hG hK d e hd he
  have hMain : ∀ᵐ x ∂μX, (∀ dy : Bool × Bool, |a.1 ((x,dy.1),dy.2)| ≤ N) ∧
      (∀ b : Bool, |a.2 (x,b)| ≤ N) := finite_direction_cell_bounds μX normG normK hG hK a ha
  filter_upwards [hC0,hCt,hMain] with x hx0 hxt hax
  let n := fun b : Bool => p ((x,b),true)
  let m := fun b : Bool => p ((x,b),false)+p ((x,b),true)
  let nt := fun b : Bool => pt ((x,b),true)
  let mt := fun b : Bool => pt ((x,b),false)+pt ((x,b),true)
  let ad := fun b : Bool => d.1 ((x,b),true)
  let bd := fun b : Bool => d.1 ((x,b),false)+d.1 ((x,b),true)
  let ae := fun b : Bool => e.1 ((x,b),true)
  let be := fun b : Bool => e.1 ((x,b),false)+e.1 ((x,b),true)
  let w := q (x,false)+q (x,true)
  let wt := qt (x,false)+qt (x,true)
  let kd := d.2 (x,false)+d.2 (x,true)
  let ke := e.2 (x,false)+e.2 (x,true)
  let V := fun (nn mm : Bool → ℝ) (ww : ℝ) (b : Bool) =>
    kd*((ae b*mm b-nn b*be b)/(mm b)^2)+ke*((ad b*mm b-nn b*bd b)/(mm b)^2)+
    ww*((2*nn b*bd b*be b-ad b*mm b*be b-ae b*mm b*bd b)/(mm b)^3)
  have hNdiff (b : Bool) : |nt b-n b| ≤ δ := by
    have hEq : nt b-n b=t*a.1 ((x,b),true) := by dsimp only [nt,n,pt,Definitions.affineDensity];ring
    rw [hEq,abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [hax.1 (b,true)] : |a.1 ((x,b),true)| ≤ 4*N) (abs_nonneg t)
  have hMdiff (b : Bool) : |mt b-m b| ≤ δ := by
    have hEq : mt b-m b=t*(a.1 ((x,b),false)+a.1 ((x,b),true)) := by
      dsimp only [mt,m,pt,Definitions.affineDensity];ring
    rw [hEq,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hax.1 (b,false),hax.1 (b,true)])) (abs_nonneg t)
  have hWdiff : |wt-w| ≤ δ := by
    have hEq : wt-w=t*(a.2 (x,false)+a.2 (x,true)) := by dsimp only [wt,w,qt,Definitions.affineDensity];ring
    rw [hEq,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hax.2 false,hax.2 true])) (abs_nonneg t)
  have hArm (b : Bool) : |V nt mt wt b-V n m w b| ≤ C*(4*Nd)*(4*Ne)*δ := by
    obtain ⟨hm0,hn0,hmB0,hw0,had,hbd,hae,hbe,hkd,hke⟩ := hx0 b
    obtain ⟨hmt,hnt,hmtB,_hwt,_hadt,_hbdt,_haet,_hbet,_hkdt,_hket⟩ := hxt b
    exact AteTargetHessianComponents.weighted_mixed_change_bound (n b) (nt b) (m b) (mt b) w wt
      (ad b) (bd b) (ae b) (be b) kd ke l B (4*Nd) (4*Ne) δ hl hm0 hmt hn0 hnt hmB0 hmtB hw0
      had hbd hae hbe hkd hke (hNdiff b) (hMdiff b) hWdiff
  change |(V nt mt wt true-V nt mt wt false)-(V n m w true-V n m w false)| ≤ (128*C)* |t| * N*Nd*Ne
  rw [show (V nt mt wt true-V nt mt wt false)-(V n m w true-V n m w false)=
    (V nt mt wt true-V n m w true)-(V nt mt wt false-V n m w false) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hArm true) (hArm false)).trans_eq (by dsimp only [δ];ring))


/-- With [strict positivity of `l`](hyp:hl); [absolute integrability of the raw slice integrand and equality of its integral with the actual target at every admissible presentation for `μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap γ AteTargetSliceComponents.binaryTargetSlice`](hyp:hRep); [for every `PQ ∈ model`, the equality `PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [admissibility and both anchor-density distances bounded by the neighborhood radius for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat r P Q p q`](hyp:hBase); [finite direction size and a positive feasible segment at the specified base for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r P Q p q d`](hyp:hd); [finite direction size and a positive feasible segment at the specified base for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r P Q p q e`](hyp:he); [a positive presented rectangle whose two density distances remain within the anchor neighborhood for `μX Measure.count Measure.count (binarySliceClass l u) model phat qhat r P Q p q d e`](hyp:hRect), [Bounds the actual target mixed derivative uniformly over the original regular bases and feasible direction rectangles](goal). -/
lemma binary_target_hessian_norm_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ binaryTargetSlice)
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × Bool) Bool)
    (hd : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q d e) :
    let B := 1+8* |u|
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    |targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) P Q
      (Definitions.CsTargetFunctional armContrastMap γ) d e| ≤ (128*B/l^2+128*B^2/l^3)*Nd*Ne := by
  let B := 1+8* |u|
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hI := binary_target_second_integral μX l u hl model γ hRep hNoShift phat qhat normG normK hG hK r P Q p q hBase d e hd he hRect
  have hBound := binary_target_mixed_integrand_bound μX l u hl model P Q p q hBase.1
    (hNoShift (P,Q) hBase.1.1) normG normK hG hK d e hd.1 he.1
  rw [hI.2]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX) (f := binaryTargetMixedIntegrand p q d e)
    (C := (128*B/l^2+128*B^2/l^3)*Nd*Ne)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm


/-- Assume [positivity `0 < l`](hyp:hl), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model armContrastMap γ binaryTargetSlice`)](hyp:hRep), and [the quantified identities and implications `∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1`](hyp:hNoShift), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q`)](hyp:hBase), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q d`)](hyp:hd), and [finite direction size together with a positive feasible regular segment (`LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat normG normK r P Q p q e`)](hyp:he), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r P Q p q d e`)](hyp:hRect), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK a`)](hyp:ha), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model phat qhat r Pt Qt (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e`)](hyp:hRectT). Then [Bounds the actual target Hessian change using the source-supplied endpoint rectangle, without imposing a smaller time domain](goal).

The conclusion in notation is `have B := 1 + 8 * |u|; have K1 := 2 / l ^ 2 + 2 * B ^ 2 / l ^ 4; have K2 := 2 / l ^ 3 + 6 * B ^ 3 / l ^ 6 + 4 * B / l ^ 4; have N := rawDirectionNorm μX Measure.count Measure.count normG normK a; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; |targetSecondRaw μX Measure.count Measure.count Pt Qt (Definitions.CsTargetFunctional armContrastMap γ) d e - targetSecondRaw μX Measure.count Measure.count P Q (Definitions.CsTargetFunctional armContrastMap γ) d e| ≤ 128 * (2 * K1 + 4 * B / l ^ 3 + B * K2) * |t| * N * Nd * Ne`. -/
lemma binary_target_hessian_change_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ binaryTargetSlice)
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ)
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hBase : RegularBase μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q)
    (d e : RawDirection (X × Bool) Bool)
    (hd : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r P Q p q d e)
    (a : RawDirection (X × Bool) Bool)
    (ha : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK a)
    (Pt : ProbabilityMeasure ((X × Bool) × Bool)) (Qt : ProbabilityMeasure (X × Bool)) (t : ℝ)
    (hRectT : RegularRectangle μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat r Pt Qt
      (Definitions.affineDensity p a.1 t) (Definitions.affineDensity q a.2 t) d e) :
    let B := 1+8* |u|
    let K1 := 2/l^2+2*B^2/l^4
    let K2 := 2/l^3+6*B^3/l^6+4*B/l^4
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    |targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) Pt Qt
        (Definitions.CsTargetFunctional armContrastMap γ) d e-
      targetSecondRaw μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) P Q
        (Definitions.CsTargetFunctional armContrastMap γ) d e| ≤
      (128*(2*K1+4*B/l^3+B*K2))* |t| * N*Nd*Ne := by
  let B := 1+8* |u|
  let K1 := 2/l^2+2*B^2/l^4
  let K2 := 2/l^3+6*B^3/l^6+4*B/l^4
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  let pt := Definitions.affineDensity p a.1 t
  let qt := Definitions.affineDensity q a.2 t
  have hDirsT := Case1GapComponents.regular_rectangle_local_directions μX
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model
    Pt Qt phat pt qhat qt normG normK d e r hd.1 he.1 hRectT
  obtain ⟨ρ,hρ,hSeg⟩ := hDirsT.1.2
  have hBaseT := Case1FeasibilityComponents.regular_base_of_segment μX
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model
    Pt Qt phat pt qhat qt d r ρ hρ.le hSeg
  have hI0 := binary_target_second_integral μX l u hl model γ hRep hNoShift phat qhat normG normK hG hK r P Q p q hBase d e hd he hRect
  have hIt := binary_target_second_integral μX l u hl model γ hRep hNoShift phat qhat normG normK hG hK r Pt Qt pt qt hBaseT d e hDirsT.1 hDirsT.2 hRectT
  have hBound := binary_target_mixed_integrand_change_bound μX l u hl model P Q p q hBase.1
    (hNoShift (P,Q) hBase.1.1) normG normK hG hK a d e ha hd.1 he.1 Pt Qt t hBaseT.1
    (hNoShift (Pt,Qt) hBaseT.1.1)
  rw [hIt.2,hI0.2,← integral_sub hIt.1 hI0.1]
  have hNorm := norm_integral_le_of_norm_le_const (μ := μX)
    (f := fun x => binaryTargetMixedIntegrand pt qt d e x-binaryTargetMixedIntegrand p q d e x)
    (C := (128*(2*K1+4*B/l^3+B*K2))* |t| * N*Nd*Ne)
    (hBound.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hNorm

/-- Assume [positivity of `l`](hyp:hl); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μX Measure.count Measure.count (binarySliceClass l u) model armContrastMap γ AteTargetSliceComponents.binaryTargetSlice`)](hyp:hRep); [the pointwise identities or nonvanishing requirements `∀ PQ ∈ model, PQ.2 = trainingMarginal PQ.1`](hyp:hNoShift); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK). Then [Proves both exact original target Hessian clauses with shared positive constants independent of the chosen directions](goal).

In notation: `∃ Lχ₂ Lχ₃, 0 < Lχ₂ ∧ 0 < Lχ₃ ∧ Assumptions.TargetHessianBounds μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK (Definitions.CsTargetFunctional armContrastMap γ) r ct Lχ₂ Lχ₃`. -/
lemma binary_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (γ : ProbabilityMeasure ((X × Bool) × Bool) → X × Bool → ℝ)
    (hRep : Assumptions.TargetSliceIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model armContrastMap γ binaryTargetSlice)
    (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1)
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r ct : ℝ) :
    ∃ Lχ₂ Lχ₃ : ℝ, 0 < Lχ₂ ∧ 0 < Lχ₃ ∧
      Assumptions.TargetHessianBounds μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat normG normK
        (Definitions.CsTargetFunctional armContrastMap γ) r ct Lχ₂ Lχ₃ := by
  let B := 1+8* |u|
  let C2 := 128*B/l^2+128*B^2/l^3
  let K1 := 2/l^2+2*B^2/l^4
  let K2 := 2/l^3+6*B^3/l^6+4*B/l^4
  let C3 := 128*(2*K1+4*B/l^3+B*K2)
  have hPos2 : 0 < 1+C2 := by dsimp only [C2,B];positivity
  have hPos3 : 0 < 1+C3 := by dsimp only [C3,K1,K2,B];positivity
  refine ⟨1+C2,1+C3,hPos2,hPos3,?_⟩
  intro P Q p q hBase
  constructor
  · intro d e hd he hRect
    have hBound := binary_target_hessian_norm_bound μX l u hl model γ hRep hNoShift phat qhat
      normG normK hG hK r P Q p q hBase d e hd he hRect
    have hNd : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d := ENNReal.toReal_nonneg
    have hNe : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e := ENNReal.toReal_nonneg
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C2 ≤ 1+C2 by linarith) hNd) hNe)
  · intro a d e ρ t hDomain hd he hRect
    dsimp only
    intro hRectT
    let Pt := signedPathLaw P (((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)).withDensityᵥ a.1) t
    let Qt := signedPathLaw Q ((μX.prod (Measure.count : Measure Bool)).withDensityᵥ a.2) t
    have hBound := binary_target_hessian_change_bound μX l u hl model γ hRep hNoShift phat qhat
      normG normK hG hK r P Q p q hBase d e hd he hRect a hDomain.1.1 Pt Qt t hRectT
    have hNa : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK a := ENNReal.toReal_nonneg
    have hNd : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d := ENNReal.toReal_nonneg
    have hNe : 0 ≤ rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e := ENNReal.toReal_nonneg
    exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C3 ≤ 1+C3 by linarith) (abs_nonneg t)) hNa) hNd) hNe)

/-- Assume [`phat` represents the density of `Phat` relative to `(binaryReference μX)`](hyp:hp); [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK). Then [Instantiates both original Hessian bounds for the unchanged binary model, actual target and original density selectors](goal). -/
lemma concrete_binary_target_hessian_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r ct : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    ∃ Lχ₂ Lχ₃ : ℝ, 0 < Lχ₂ ∧ 0 < Lχ₃ ∧
      Assumptions.TargetHessianBounds μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χ r ct Lχ₂ Lχ₃ := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact hPQ.2
  have hRep := concrete_binary_target_slice_representation μX Phat phat hp l u r hl
  exact binary_target_hessian_bounds μX l u hl model
    (fun P => Definitions.selectedGamma binaryGammaSlice (p P)) hRep hNoShift
    (p Phat) (q (trainingMarginal Phat)) normG normK hG hK r ct

end Papers.GeneralFunctional.AteTargetHessianComponents
