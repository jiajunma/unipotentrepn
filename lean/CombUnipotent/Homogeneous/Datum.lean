import CombUnipotent.Homogeneous.Regular

/-! # Equivariant descent on the presentation of a homogeneous orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

def pairCoords {H : Type} (r : G → ι → ℂ) (s : H → ι → ℂ) (p : G × H) : ι ⊕ ι → ℂ :=
  Sum.elim (r p.1) (s p.2)

abbrev Vec (n : ℕ) := Fin n → ℂ

/-- A trivialization upstairs need not be invariant. The map from the fibre at
g to the fibre at h is transport by h g⁻¹. The gluing arrow goes from gu to g.
The square compares two paths from gu to h over the same pair of base points. -/
structure Datum (U : α → Subgroup G) (r : G → ι → ℂ) where
  base : α
  n : ℕ
  move : G → G → Module.End ℂ (Vec n)
  glue : G → U base → Module.End ℂ (Vec n)
  move_self : ∀ g x, move g g x = x
  move_comp : ∀ g h k x, move h k (move g h x) = move g k x
  glue_one : ∀ g x, glue g 1 x = x
  glue_mul : ∀ g u v x, glue g u (glue (g*u.val) v x) = glue g (u*v) x
  square : ∀ g h u x, move g h (glue g u x) =
    glue h u (move (g*u.val) (h*u.val) x)
  regularMove : Family (pairCoords r r) (fun p ↦ move p.1 p.2)
  regularGlue : Family (pairCoords r (fun u : U base ↦ r u.val)) (fun p ↦ glue p.1 p.2)

namespace Datum
variable (A : Datum U r)

abbrev space := Vec A.n

def transport (g h : G) : A.space ≃ₗ[ℂ] A.space :=
  { A.move g h with
    invFun := A.move h g
    left_inv := fun x ↦ (A.move_comp _ _ _ x).trans (A.move_self g x)
    right_inv := fun x ↦ (A.move_comp _ _ _ x).trans (A.move_self h x) }

theorem move_from (a : G) : Family r (A.move a) := by
  refine A.regularMove.pull (fun g ↦ (a,g)) ?_
  rintro (i|i)
  · exact Poly.constant (r a i)
  · exact Poly.coord i

theorem move_to (a : G) : Family r (fun g ↦ A.move g a) := by
  refine A.regularMove.pull (fun g ↦ (g,a)) ?_
  rintro (i|i)
  · exact Poly.coord i
  · exact Poly.constant (r a i)

theorem glue_at (g : G) : Family (fun u : U A.base ↦ r u.val) (A.glue g) := by
  refine A.regularGlue.pull (fun u ↦ (g,u)) ?_
  rintro (i|i)
  · exact Poly.constant (r g i)
  · exact Poly.coord i

/-- Action on the fibre at the identity lift of the base point. -/
def act : U A.base →* Module.End ℂ A.space where
  toFun u := A.glue 1 u ∘ₗ A.move 1 u.val
  map_one' := by
    apply LinearMap.ext
    intro x
    change A.glue 1 1 (A.move 1 1 x) = x
    rw [A.glue_one,A.move_self]
  map_mul' u v := by
    apply LinearMap.ext
    intro x
    change A.glue 1 (u*v) (A.move 1 (u.val*v.val) x) =
      A.glue 1 u (A.move 1 u.val (A.glue 1 v (A.move 1 v.val x)))
    rw [A.square,one_mul,A.move_comp,← A.glue_mul,one_mul]

theorem act_regular : Stabilizer.Polynomial U r A.act :=
  (A.glue_at 1).comp ((A.move_from 1).pull (fun u : U A.base ↦ u.val)
    (fun i ↦ Poly.coord i))

def fibre : Stabilizer.Entry U r := ⟨A.base,A.n,A.act,A.act_regular⟩

theorem gauge (g : G) (u : U A.base) (x : A.space) :
    A.glue g u (A.move 1 (g*u.val) x) = A.move 1 g (A.act u x) := by
  change _ = A.move 1 g (A.glue 1 u (A.move 1 u.val x))
  rw [A.square,one_mul,A.move_comp]

end Datum

end BMSZ.Homogeneous
