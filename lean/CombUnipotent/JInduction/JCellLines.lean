import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The two coefficient tests give the line alternatives on the actual subtype. -/
theorem verma_cell_lines (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ d)) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : ∀ j k : ↥(Z.doubleCell P c lam u), (fun j k : ↥(Z.doubleCell P c lam u) => edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j.val k.val ∨ edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j.val k.val) j k → (∃ t : ℂ, v k.val = t • v j.val) ∨ (∃ t : ℂ, f k.val = t • f j.val) := by
  intro j k h
  rcases h with h | h
  · exact Or.inr (hl j.val j.property k.val k.property h)
  · exact Or.inl (hr j.val j.property k.val k.property h)

end BMSZ.Counting.Continuation.AV.Standards
