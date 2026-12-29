import CombUnipotent.Howe.WeylActions

/-!
# Fixed operators inside an ambient endomorphism algebra

In a representation the full endomorphism algebra may strictly
contain the Weyl algebra. Take invariants after restricting to
the generated subalgebra. The resulting equality retains the
ambient operator as the element of the range.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

def fixedInside (G : Set (Module.End ℂ E)) : Subalgebra ℂ D :=
  (a.restrict.fixed G).map a.algebra.val

theorem restricted_moves {T : Module.End ℂ E} (h : a.moves u T) (hu : u ∈ a.algebra) :
    a.restrict.moves ⟨u,hu⟩ T :=
  fun x ↦ Subtype.ext (h x)

theorem fixedInside_eq {X : Type} (ω : X → D) (hw : ∀ x, ω x ∈ a.algebra)
    {G : Set (Module.End ℂ E)}
    (h : a.restrict.fixed G =
      Algebra.adjoin ℂ (Set.range fun x ↦ (⟨ω x,hw x⟩ : a.algebra))) :
    a.fixedInside G = Algebra.adjoin ℂ (Set.range ω) := by
  rw [fixedInside,h,AlgHom.map_adjoin,← Set.range_comp]
  rfl

theorem fixedInside_mem (G : Set (Module.End ℂ E)) {u : a.algebra} :
    u.val ∈ a.fixedInside G ↔ u ∈ a.restrict.fixed G := by
  constructor
  · rintro ⟨v,hv,e⟩
    exact (show v = u from Subtype.ext e) ▸ hv
  exact fun h ↦ ⟨u,h,rfl⟩

end CCR
end BMSZ.Howe
