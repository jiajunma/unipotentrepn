import CombUnipotent.Homogeneous.ProductPull

/-! # Algebraic groups in the coordinates used by their points -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}

/-- Explicit hypotheses on the affine group. The coordinate functions
are actual functions and all K-valued characters of the ring are realized. -/
structure GroupCoords (B : CoordAlg K G) : Prop where
  finite : Algebra.FiniteType K B
  points : AllPoints B
  separates : Separates B
  mul : RegularPull (productRing B B) B (fun p ↦ p.1 * p.2)
  inv : RegularPull B B (fun x ↦ x⁻¹)

namespace GroupCoords

theorem left (h : GroupCoords B) (g : G) : RegularPull B B (fun x ↦ g * x) :=
  h.mul.comp ((RegularPull.const B B g).pair (RegularPull.id B))

theorem right (h : GroupCoords B) (g : G) : RegularPull B B (fun x ↦ x * g) :=
  h.mul.comp ((RegularPull.id B).pair (RegularPull.const B B g))

theorem quotient (h : GroupCoords B) :
    RegularPull (productRing B B) B (fun p ↦ p.1⁻¹ * p.2) :=
  h.mul.comp ((h.inv.comp (RegularPull.fst B B)).pair (RegularPull.snd B B))

theorem prod (h : GroupCoords B) (k : GroupCoords C) :
    GroupCoords (productRing B C) := by
  have := h.finite
  have := k.finite
  refine ⟨product_finite _ _,h.points.prod k.points,h.separates.prod k.separates,?_,
    h.inv.prod k.inv⟩
  let D := productRing B C
  have a := RegularPull.fst D D
  have b := RegularPull.snd D D
  have l := RegularPull.fst B C
  have r := RegularPull.snd B C
  exact (h.mul.comp ((l.comp a).pair (l.comp b))).pair
    (k.mul.comp ((r.comp a).pair (r.comp b)))

end GroupCoords

end BMSZ.Homogeneous
