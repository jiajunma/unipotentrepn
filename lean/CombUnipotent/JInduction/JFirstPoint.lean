import CombUnipotent.JInduction.JFirstNonzero
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A nonzero homogeneous operator is detected by a scalar value. -/
theorem verma_degree_point_ne (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) :
    (R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u)) ≠ 0 ↔ (∃ ν x, Z.numerator P c lam u d ν x ≠ 0) := by
  rw [verma_degree_operator_ne Z P c lam u d]
  constructor
  · rintro ⟨ν, hν⟩
    have h : ∃ x, Z.numerator P c lam u d ν x ≠ 0 := by
      by_contra h
      push_neg at h
      apply hν
      funext x
      exact h x
    obtain ⟨x, hx⟩ := h
    exact ⟨ν, x, hx⟩
  · rintro ⟨ν, x, hx⟩
    refine ⟨ν, ?_⟩
    intro hν
    apply hx
    have h := congrFun hν x
    simpa using h

end BMSZ.Counting.Continuation.AV.Standards
