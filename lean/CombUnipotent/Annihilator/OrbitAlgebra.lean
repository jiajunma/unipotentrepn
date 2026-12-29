import CombUnipotent.Annihilator.OrbitCharacters
import CombUnipotent.Annihilator.Regular

/-! # The orbit sum in the actual character algebra
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Tensors
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} (T : Tensors Q)

theorem orbit_in_algebra (δ : Q.Q) (s : Finset Q.Q)
    (hs : ∀ β, β ∈ s ↔ ∃ w : R.weyl, Q.linear w δ = β) :
  (∑ β ∈ s, AddMonoidAlgebra.single β (1 : ℂ)) ∈ T.ring := by
  obtain ⟨n, F, a, h⟩ := T.orbit_characters δ
  have eq := congrArg ((irrBasis Q.Q).constr ℂ (fun β : Q.Q ↦ AddMonoidAlgebra.single β (1 : ℂ)))
    (h s hs)
  simp only [map_sum, map_smul, weightSum_apply, Basis.constr_basis] at eq
  change (∑ i, a i • T.character (F i)) = ∑ β ∈ s, AddMonoidAlgebra.single β (1 : ℂ) at eq
  rw [← eq]
  apply T.ring.sum_mem
  intro i _
  exact T.ring.smul_mem (T.element (F i)).property (a i)

end BMSZ.Counting.Continuation.AV.Tensors
