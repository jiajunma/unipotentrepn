import CombUnipotent.AC.ReesAtZero
import CombUnipotent.AC.ReesIntervalProjection

/-! # Exactness of the change of operator ring at the origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A R : Type} [Ring A] [Ring R] (σ : A →+* R) (hs : Function.Surjective σ)
    {X Y : ModuleCat.{0} A} {D : ModuleCat.{0} R → Prop}

def isoAtZero (hx : killed σ X) (hy : killed σ Y) (e : X ≃ₗ[A] Y) :
    atZero σ hs X hx ≃ₗ[R] atZero σ hs Y hy :=
  LinearEquiv.ofBijective (mapAtZero σ hs hx hy e.toLinearMap) e.bijective

theorem exact_at_zero (hx : killed σ X) (U : Submodule A X)
    (hu : killed σ (ModuleCat.of A U)) (hq : killed σ (ModuleCat.of A (X ⧸ U))) :
    ∃ V : Submodule R (atZero σ hs X hx),
      Nonempty (atZero σ hs (ModuleCat.of A U) hu ≃ₗ[R] V) ∧
      Nonempty ((atZero σ hs X hx ⧸ V) ≃ₗ[R] atZero σ hs (ModuleCat.of A (X ⧸ U)) hq) := by
  let i := mapAtZero σ hs hu hx U.subtype
  let q := mapAtZero σ hs hx hq U.mkQ
  have hi : Function.Injective i := U.subtype_injective
  have hq' : Function.Surjective q := U.mkQ_surjective
  have e : q.ker = i.range := by
    ext x
    change U.mkQ (show X from x) = 0 ↔ ∃ z : U, U.subtype z = (show X from x)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨z,h⟩ ↦ h ▸ z.prop⟩
  refine ⟨i.range, ⟨LinearEquiv.ofInjective i hi⟩, ?_⟩
  rw [← e]
  exact ⟨q.quotKerEquivOfSurjective hq'⟩

/-- Modules supported at the origin in the parameter plane whose descended
action lies in the given class of operator modules. -/
def overZero (D : ModuleCat.{0} R → Prop) (X : ModuleCat.{0} A) : Prop :=
  ∃ h : killed σ X, D (atZero σ hs X h)

theorem over_zero_parts (hd : subquotients D) : subquotients (overZero σ hs D) := by
  constructor
  · rintro X Y e ⟨hx,h⟩
    have hy := (killed_parts σ).1 (X := X) (Y := Y) e hx
    exact ⟨hy, hd.1 (X := atZero σ hs X hx) (Y := atZero σ hs Y hy) (isoAtZero σ hs hx hy e) h⟩
  · rintro X ⟨hx,h⟩ U
    obtain ⟨hu,hq⟩ := (killed_parts σ).2 X hx U
    obtain ⟨V,⟨i⟩,⟨q⟩⟩ := exact_at_zero σ hs hx U hu hq
    obtain ⟨a,b⟩ := hd.2 _ h V
    exact ⟨⟨hu,hd.1 (X := ModuleCat.of R V) (Y := atZero σ hs _ hu) i.symm a⟩,⟨hq,hd.1 (X := ModuleCat.of R (atZero σ hs X hx ⧸ V)) (Y := atZero σ hs _ hq) q b⟩⟩

end BMSZ.AC.Rees
