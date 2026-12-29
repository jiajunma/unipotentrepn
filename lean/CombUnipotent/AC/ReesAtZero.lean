import CombUnipotent.AC.ReesAnnihilated
import CombUnipotent.AC.ReesQuotientAction
import CombUnipotent.AC.OrbitSubquotients

/-! # Changing the operator ring only on modules killed by the origin ideal
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A R : Type} [Ring A] [Ring R] (σ : A →+* R)

/-- The operator action is killed by the kernel of specialization. -/
def killed (X : ModuleCat.{0} A) : Prop :=
  ∀ a : A, σ a = 0 → ∀ x : X, a • x = 0

theorem killed_parts : subquotients (killed σ) :=
  ⟨fun {_ _} e h ↦ annihilates_transfer σ h e,
    fun _ h U ↦ annihilates_subquotients σ h U⟩

variable (hs : Function.Surjective σ) {X Y : ModuleCat.{0} A}

@[reducible] def actionAtZero (hs : Function.Surjective σ) (h : killed σ X) : Module R X :=
  Module.compHom X (quotient_action σ h hs).choose

theorem smul_zero_action (h : killed σ X) (a : A) (x : X) :
    let := actionAtZero σ hs h
    σ a • x = a • x := by
  exact (quotient_action σ h hs).choose_spec a x

/-- The same additive group with the induced action at the origin. -/
def atZero (hs : Function.Surjective σ) (X : ModuleCat.{0} A) (h : killed σ X) :
    ModuleCat.{0} R :=
  letI := actionAtZero σ hs h
  ModuleCat.of R X

def mapAtZero (hx : killed σ X) (hy : killed σ Y) (f : X →ₗ[A] Y) :
    atZero σ hs X hx →ₗ[R] atZero σ hs Y hy where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    letI := actionAtZero σ hs hx
    letI := actionAtZero σ hs hy
    suffices ∀ (b : R) (x : X), f (b • x) = b • f x from this
    intro b x
    obtain ⟨a,rfl⟩ := hs b
    rw [smul_zero_action σ hs hx, smul_zero_action σ hs hy, map_smul]

end BMSZ.AC.Rees
