import CombUnipotent.CrossAction.CanonicalWall
import CombUnipotent.Continuation.Survivors

/-! # Compute the wall map on labels and classify the complement of its image -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Continuation

namespace Singular
variable (P : WallProduct)

/-- The canonical regular label, read from the matching of basal classes. -/
def regular (w : P.B × P.C) : P.T := (P.basal w.1 w.2).choose

theorem regular_spec (w : P.B × P.C) :
    P.inc (P.product.basal w) = P.t.basal (regular P w) := by
  change P.inc ((P.b.basal.tensorProduct P.g.basal) w) = _
  rw [Basis.tensorProduct_apply]
  exact (P.basal _ _).choose_spec

theorem regular_injective : Function.Injective (regular P) := by
  intro x y h
  exact P.product.basal.injective (P.inj (by rw [regular_spec,regular_spec,h]))

theorem evaluation (w : P.B × P.C) :
    P.t.ev (P.t.basal (regular P w)) =
      P.wall (P.product.ev (P.product.basal w)) := by
  rw [← regular_spec]
  exact (P.product.commutes P.t P.inc _).symm

theorem join_spec (w : P.U × P.R) :
    P.t.lift (P.join w) = regular P (P.product.lift w) := by
  have h : P.t.ev (P.t.basal (regular P (P.product.lift w))) = P.t.irr (P.join w) := by
    rw [evaluation,P.product.hit]
    exact (P.survives w).choose_spec
  obtain ⟨z,hz⟩ := P.t.survives (regular P (P.product.lift w))
    (by rw [h]; exact P.t.irr.ne_zero _)
  have e : z = P.join w := P.t.irr.injective (by rw [← P.t.hit,hz,h])
  rw [← e,hz]

/-- A singular label is missed exactly when its unique regular lift
lies outside the matched parameters. -/
theorem join_range (z : P.S) :
    z ∈ Set.range P.join ↔ P.t.lift z ∈ Set.range (regular P) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(join_spec P w).symm⟩
  rintro ⟨x,hx⟩
  have h : P.product.ev (P.product.basal x) ≠ 0 := by
    intro e
    apply P.t.irr.ne_zero z
    rw [← P.t.hit,← hx,evaluation,e,map_zero]
  obtain ⟨w,rfl⟩ := P.product.survives x h
  exact ⟨w,P.t.lift_injective ((join_spec P w).trans hx)⟩

theorem bijective (h : Function.Surjective (regular P)) : Function.Bijective P.join :=
  ⟨P.injective,fun z ↦ (join_range P z).mpr (h _)⟩

end Singular

end Canonical

end BMSZ.Counting.CrossAction
