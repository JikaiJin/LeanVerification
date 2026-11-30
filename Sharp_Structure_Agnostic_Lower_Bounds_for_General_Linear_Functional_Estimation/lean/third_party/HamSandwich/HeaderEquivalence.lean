module
public import HamSandwich.SphereOddDegree.AlgebraicTopology.BarycentricSubdivisionCone
open SphereOddDegree SphereOddDegree.AffineBarycentricSubdivision
example {k : ℕ} :
    ContinuousOn (coneTail (k := k))
      (Set.ofPred (fun x : Delta (k + 1) => (x : Fin (k + 1 + 1) → ℝ) 0 ≠ 1)) ↔
    ContinuousOn (coneTail (k := k))
      (Set.ofPred (fun x : Delta (k + 1) => x 0 ≠ 1)) := Iff.rfl
