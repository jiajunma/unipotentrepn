import CombUnipotent.Cartans.QuatCTable
import CombUnipotent.Cartans.QuatDTable

/-! # Orbit representatives in the same coordinates as the two actual tables -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Diagonal Roots
variable {u p q : ℕ} {G : Type} [Fintype G]

namespace CShape
variable (x : CShape u G p q)
abbrev axes := Axis (Fin u ⊕ Fin x.t) (Planes x.s x.r)
abbrev order := letters (Fin u) (Fin x.t) (Planes x.s x.r)

theorem frame (v : SignedPerm x.axes) (hv : Good (colors x.order v)) :
    ∃ (a : H (Fin u ⊕ Fin x.t)) (y : Cross (Letters u) G),
      v * block x.order (x.physical.into y) = pairMove _ a := by
  obtain ⟨a,w,hw⟩ := transitive x.order v 1 hv (canonical _ _ _)
  obtain ⟨z,rfl⟩ := (fullEquiv u x.t x.s x.r).surjective w
  obtain ⟨y,rfl⟩ := x.ambient.surjective z
  exact ⟨a,y,hw.trans (mul_one _)⟩

theorem stabilizer :
    (realMap (Fin u ⊕ Fin x.t) blocks).range.comap ((block x.order).comp x.physical.into) =
      x.line.incl.range := x.physical.subgroup

theorem sign (z : x.line.K) (w : H (Fin u ⊕ Fin x.t) × CompactC x.s x.r)
    (h : block x.order (x.physical.into (x.line.incl z)) = realMap _ blocks w) :
    x.line.sign z = imaginary _ (signC x.s x.r) w :=
  x.physical.return_sign blocks_injective z w h
end CShape

namespace DShape
variable (x : DShape u G)
abbrev axes := Axis (Fin u ⊕ Fin x.t) (Fin x.k)
abbrev order := letters (Fin u) (Fin x.t) (Fin x.k)

theorem frame (v : SignedPerm x.axes) (hv : Good (colors x.order v)) (he : parity v = 1) :
    ∃ (a : H (Fin u ⊕ Fin x.t)) (y : Wreath.joint (Letters u) G),
      v * block x.order (x.physical.into y) = pairMove _ a := by
  obtain ⟨a,w,hw⟩ := transitive_D x.order v 1 hv (canonical _ _ _) (he.trans (map_one _).symm)
  obtain ⟨y,rfl⟩ := x.ambient.surjective w
  exact ⟨a,y,hw.trans (mul_one _)⟩

theorem stabilizer :
    (realMap (Fin u ⊕ Fin x.t) permute).range.comap ((block x.order).comp x.physical.into) =
      x.line.incl.range := x.physical.subgroup

theorem sign (z : x.line.K) (w : H (Fin u ⊕ Fin x.t) × Perm (Fin x.k))
    (h : block x.order (x.physical.into (x.line.incl z)) = realMap _ permute w) :
    x.line.sign z = imaginary _ (ordinary true) w :=
  x.physical.return_sign (fun _ _ he ↦ congrArg SignedPerm.π he) z w h
end DShape

end BMSZ.Counting.CartanQ
