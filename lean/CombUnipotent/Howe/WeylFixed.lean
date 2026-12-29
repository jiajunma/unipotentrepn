import CombUnipotent.Howe.WeylRotation

/-!
# Invariant operators and their symbols

An operator fixed by the changes of generators attached to a set
of symplectic maps has an invariant leading polynomial. The symbols
coming from any one subalgebra form a graded subalgebra.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

def fixed (G : Set (Module.End ℂ E)) : Subalgebra ℂ D where
  carrier := {u | ∀ g ∈ G, ∀ f : D →ₐ[ℂ] D, (∀ x, f (a.gen x) = a.gen (g x)) → f u = u}
  zero_mem' _ _ f _ := f.map_zero
  one_mem' _ _ f _ := f.map_one
  add_mem' hx hy g hg f h := (map_add f _ _).trans (congrArg₂ (· + ·) (hx g hg f h) (hy g hg f h))
  mul_mem' hx hy g hg f h := (map_mul f _ _).trans (congrArg₂ (· * ·) (hx g hg f h) (hy g hg f h))
  algebraMap_mem' c _ _ f _ := f.commutes c

variable [Nontrivial D] {G : Set (Module.End ℂ E)}

theorem invariant_symbol [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    (full : a.algebra = ⊤) (hg : ∀ g ∈ G, ∀ x y, B (g x) (g y) = B x y)
    (hu : u ∈ a.piece n) (h : u ∈ a.fixed G) : a.symbol n u ∈ invariant G n := by
  refine ⟨a.polynomial hu,fun g hmem x ↦ ?_⟩
  have f := a.rotate_gen g (hg g hmem) hB full
  have e := a.map_symbol a _ g f hu x
  rw [h g hmem _ f] at e
  exact e

variable (S : Subalgebra ℂ D)

def symbols (n : ℕ) : Submodule ℂ (E → ℂ) :=
  (a.piece n ⊓ S.toSubmodule).map (a.symbol n)

theorem symbols_mul : a.symbols S n * a.symbols S m ≤ a.symbols S (n+m) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,⟨hu,h⟩,rfl⟩ _ ⟨v,⟨hv,k⟩,rfl⟩
  exact ⟨u*v,⟨a.product hu hv,S.mul_mem h k⟩,a.symbol_mul hu hv⟩

theorem symbols_one : 1 ≤ a.symbols S 0 := by
  apply Submodule.one_le.mpr
  exact ⟨1,⟨a.unit_mem 0,S.one_mem⟩,a.symbol_one⟩

end CCR
end BMSZ.Howe
