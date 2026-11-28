module
public import Papers.CateLrNov22.Prior.Helpers.SchwartzEnergy
public section
namespace Papers.CateLrNov22.Prior.NativeFourier.TISchwartzWeight
open MeasureTheory
/-- For any complex Schwartz function F and real exponent a,
[the squared modulus of F, weighted by $(1+\|x\|^2)^a$, is integrable with respect to Lebesgue measure](goal). -/
lemma weighted_integrable {d : ℕ} (F : SchwartzMap (Euclid d) ℂ) (a : ℝ) :
    Integrable (fun x => (1+‖x‖^2)^a * ‖F x‖^2) (volume : Measure (Euclid d)) :=
  Papers.CateLrNov22.Prior.schwartz_weighted_energy_integrable F a
end Papers.CateLrNov22.Prior.NativeFourier.TISchwartzWeight
