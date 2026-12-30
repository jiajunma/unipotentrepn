import CombUnipotent.Howe.EvenMaximal
import CombUnipotent.Howe.WeylInside

/-! # Quadratic products fixed under sign changes in the Weyl algebra -/

noncomputable section
namespace BMSZ.Howe.CCR
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)

variable {G : Set (Module.End ℂ E)}

theorem inside_le (G : Set (Module.End ℂ E)) : a.fixedInside G ≤ a.algebra := by
  rintro _ ⟨w,_,rfl⟩
  exact w.prop

theorem inside_pair
    (hs : ∀ g ∈ G, ∃ c : ℂ, c*c = 1 ∧ ∀ x, g x = c • x)
    (x y : E) (u : D) (hu : u ∈ a.fixedInside G) :
    a.gen x * u * a.gen y ∈ a.fixedInside G := by
  let v : a.algebra := ⟨u,a.inside_le G hu⟩
  have hv : v ∈ a.restrict.fixed G := (a.fixedInside_mem G).mp hu
  let z := a.restrict.gen x * v * a.restrict.gen y
  refine (a.fixedInside_mem G (u := z)).mpr ?_
  intro g hg f hf
  obtain ⟨c,hc,h⟩ := hs g hg
  dsimp only [z]
  rw [map_mul,map_mul,hf,hf,hv g hg f hf,h x,h y,map_smul,map_smul,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,hc,one_smul]

theorem inside_maximal [Nontrivial D] [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    {R : Type} [Ring R] [Algebra ℂ R] (w : R →ₐ[ℂ] D)
    (hw : w.range = a.fixedInside G)
    (hs : ∀ g ∈ G, ∃ c : ℂ, c*c = 1 ∧ ∀ x, g x = c • x) :
    IsCoatom (TwoSidedIdeal.ker w) := by
  apply a.quadratic_maximal hB
  · rw [hw]; exact a.inside_le G
  rw [hw]
  exact a.inside_pair hs

end BMSZ.Howe.CCR
