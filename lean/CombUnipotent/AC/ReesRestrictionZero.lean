import CombUnipotent.AC.ReesRestriction

/-! # Intertwining the scalar actions before and after descent
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k A R Γ : Type} [CommRing k] [Ring A] [Ring R] [Algebra k A] [Algebra k R]
    (σ : A →ₐ[k] R) (hs : Function.Surjective σ) {X : ModuleCat.{0} A}
    (hx : killed σ.toRingHom X)

def identityAtZero : underlying (algebraMap k A) X →ₗ[k]
    underlying (algebraMap k R) (atZero σ.toRingHom hs X hx) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' := by
    let := actionAtZero σ.toRingHom hs hx
    intro c x
    suffices ∀ x : X, algebraMap k A c • x = algebraMap k R c • x from this x
    intro y
    rw [← σ.commutes]
    exact (smul_zero_action σ.toRingHom hs hx _ y).symm

theorem identity_onto : Function.Surjective (identityAtZero σ hs hx) :=
  fun y ↦ ⟨y,rfl⟩

theorem identity_intertwines (v : Γ → Aˣ) (u : Γ → Rˣ)
    (hu : ∀ g, σ (v g) = (u g : R)) (g : Γ) (x : underlying (algebraMap k A) X) :
    identityAtZero σ hs hx (linearMove v k X g x) =
      linearMove u k (atZero σ.toRingHom hs X hx) g (identityAtZero σ hs hx x) := by
  let := actionAtZero σ.toRingHom hs hx
  suffices ∀ x : X, (v g : A) • x = (u g : R) • x from this x
  intro y
  rw [← hu]
  exact (smul_zero_action σ.toRingHom hs hx _ y).symm

end BMSZ.AC.Rees
