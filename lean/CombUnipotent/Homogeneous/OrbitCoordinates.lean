import CombUnipotent.Homogeneous.GroupCoordinates

/-! # The coordinate ring of an orbit pulled back to the group -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {A : CoordAlg K G} {D : CoordAlg K H} {U : Subgroup G} {W : Subgroup H}

/-- The algebra A is viewed on G by pullback along the orbit map. No
surjectivity statement on characters of A is part of the hypotheses. -/
structure OrbitAlgebra (U : Subgroup G) (A B : CoordAlg K G) : Prop where
  group : GroupCoords B
  sub : A ≤ B
  fibres : ∀ g h, evalAt A g = evalAt A h ↔ g⁻¹ * h ∈ U
  left : ∀ g : G, RegularPull A A (fun x ↦ g * x)

namespace OrbitAlgebra

theorem fixed (q : OrbitAlgebra U A B) {f : G → K} (hf : f ∈ A) (g : G) (u : U) :
    f (g * u.val) = f g :=
  DFunLike.congr_fun ((q.fibres g (g * u.val)).mpr
    (by rw [inv_mul_cancel_left]; exact u.property)).symm (⟨f,hf⟩ : A)

theorem preimage (q : OrbitAlgebra U A B) {x y : G} (h : ∀ a : A, a.val x = a.val y) :
    ∃ u : U, x * u.val = y :=
  ⟨⟨x⁻¹ * y,(q.fibres x y).mp (AlgHom.ext h)⟩,mul_inv_cancel_left x y⟩

theorem trivial (h : GroupCoords B) : OrbitAlgebra ⊥ B B := by
  refine ⟨h,le_rfl,fun x y ↦ ?_,h.left⟩
  simpa only [Subgroup.mem_bot,inv_mul_eq_one,eq_comm] using h.separates.eq_iff (a := x) (b := y)

theorem prod (q : OrbitAlgebra U A B) (r : OrbitAlgebra W D C) :
    OrbitAlgebra (U.prod W) (productRing A D) (productRing B C) := by
  refine ⟨q.group.prod r.group, product_le q.sub r.sub,?_,fun g ↦
    (q.left g.1).prod (r.left g.2)⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩
  rw [product_fibres,q.fibres,r.fibres]
  rfl

theorem parameter (q : OrbitAlgebra U A B) (h : GroupCoords C) :
    OrbitAlgebra ((⊥ : Subgroup H).prod U) (productRing C A) (productRing C B) :=
  (trivial h).prod q

end OrbitAlgebra

end BMSZ.Homogeneous
