import CombUnipotent.AC.ReesAtZero

/-! # Restriction of scalars on operator modules and their intertwiners
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R S Γ : Type} [Ring R] [Ring S] (σ : S →+* R)
    (u : Γ → Rˣ) {X Y : ModuleCat.{0} R}

/-- The coordinate or scalar module underneath an operator module. -/
def underlying (X : ModuleCat.{0} R) : ModuleCat.{0} S :=
  letI := Module.compHom X σ
  ModuleCat.of S X

def forgetMap (f : X →ₗ[R] Y) : underlying σ X →ₗ[S] underlying σ Y where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun s ↦ map_smul f (σ s)

def forgetIso (e : X ≃ₗ[R] Y) : underlying σ X ≃ₗ[S] underlying σ Y :=
  LinearEquiv.ofBijective (forgetMap σ e.toLinearMap) e.bijective

/-- The compact operators act on the same additive group over every
coefficient ring. They need not be linear for the coordinate algebra. -/
def move (X : ModuleCat.{0} R) (g : Γ) : X →+ X :=
  Module.toAddMonoidEnd R X (u g)

theorem move_map (f : X →ₗ[R] Y) (g : Γ) (x : X) :
    f (move u X g x) = move u Y g (f x) := map_smul f (u g : R) x

variable {k : Type} [CommRing k] [Algebra k R]

/-- The action of the very same units on the underlying scalar space. -/
def linearMove (k : Type) [CommRing k] [Algebra k R] (X : ModuleCat.{0} R) (g : Γ) :
    Module.End k (underlying (algebraMap k R) X) where
  toFun := move u X g
  map_add' := (move u X g).map_add
  map_smul' := by
    intro a x
    suffices ∀ x : X, (u g : R) • (algebraMap k R a • x) =
        algebraMap k R a • ((u g : R) • x) from this x
    intro y
    rw [← mul_smul,← mul_smul,Algebra.commutes]

theorem linear_move_map (f : X →ₗ[R] Y) (g : Γ)
    (x : underlying (algebraMap k R) X) :
    forgetMap (algebraMap k R) f (linearMove u k X g x) =
      linearMove u k Y g (forgetMap (algebraMap k R) f x) :=
  move_map u f g x

end BMSZ.AC.Rees
