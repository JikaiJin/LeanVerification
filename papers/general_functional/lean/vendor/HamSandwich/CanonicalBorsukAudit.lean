module

public import HamSandwich.SphereOddDegree.BorsukUlam

@[expose] public section

namespace HamSandwichPortAudit

/-- The ordinary antipode, stated directly on Mathlib's Euclidean unit sphere. -/
def antipode {d : ℕ}
    (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ⟨-x.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using x.property⟩

/-- Signature audit: the canonical sphere, Euclidean codomain, and ordinary antipode.
There is no assumed odd-degree, homology-computation, or Borsuk–Ulam premise. -/
theorem canonicalBorsukUlam (n : ℕ)
    (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f x = f (antipode x) := by
  obtain ⟨x, hx⟩ := SphereOddDegree.borsuk_ulam f
  exact ⟨x, hx⟩

#print canonicalBorsukUlam
#print axioms canonicalBorsukUlam
#print axioms SphereOddDegree.borsuk_ulam

end HamSandwichPortAudit
