import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.Adjoint
import CombUnipotent.Annihilator.TraceCentral
import CombUnipotent.Annihilator.Twist

/-! # The full centre and the abelian case of Duflo's theorem
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

variable {U : Type} [Ring U] [Algebra ℂ U]

/-- A specified character detects exactly the central elements of a
primitive ideal, including when the underlying algebra is noncommutative. -/
theorem PrimitiveAt.central_iff {χ : TypeAPacket.Character U} {J : TwoSidedIdeal U}
    (h : PrimitiveAt χ J) (z : Subalgebra.center ℂ U) : z.val ∈ J ↔ χ z = 0 := by
  refine ⟨?_, h.1 z⟩
  obtain ⟨ho, M, hs, rfl⟩ := h
  intro hz
  obtain ⟨v, hv, he⟩ := (generalized_of_over ho).eigen hs.1 z
  exact (smul_eq_zero.mp (he.symm.trans (Annihilator.mem.mp hz v))).resolve_right hv

theorem PrimitiveAt.eq_of_central {χ : TypeAPacket.Character U} {J L : TwoSidedIdeal U}
    (h : PrimitiveAt χ J) (g : PrimitiveAt χ L)
    (hc : ∀ x : U, x ∈ Subalgebra.center ℂ U) : J = L := by
  apply SetLike.ext
  intro x
  exact (h.central_iff ⟨x, hc x⟩).trans (g.central_iff ⟨x, hc x⟩).symm

variable {D : LieData}

theorem LieData.central_of_abelian (D : LieData) (h : ∀ x y : D.L, ⁅x, y⁆ = 0)
    (z : D.U) : z ∈ Subalgebra.center ℂ D.U := by
  have hs (x : D.L) : D.gen x ∈ Subalgebra.center ℂ D.U := by
    apply Arrays.central_of_generators
    intro y
    apply sub_eq_zero.mp
    rw [← D.bracket_gen]
    change D.gen ⁅y, x⁆ = 0
    rw [h, map_zero]
  apply Arrays.central_of_generators
  intro x
  exact (Subalgebra.mem_center_iff.mp (hs x) z).symm

namespace Standards
variable {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

/-- The entire Duflo statement for an abelian Lie algebra, including the
zero Lie algebra, follows from the full centre. -/
theorem duflo_abelian (h : ∀ x y : D.L, ⁅x, y⁆ = 0) (c : Central R) :
    Z.DufloAt c := by
  intro ν J hj
  have hl : PrimitiveAt (c.χ ν) (Y.obj (Z.label ν)).ann :=
    ⟨Z.head c ν, _, Y.simple _, rfl⟩
  exact ⟨1, hl.eq_of_central hj (D.central_of_abelian h)⟩

end Standards

end BMSZ.Counting.Continuation.AV
