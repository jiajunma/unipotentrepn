import CombUnipotent.AC.ReesExactAtZero

/-! # Extensions of descended modules within the killed category
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A R : Type} [Ring A] [Ring R] (σ : A →+* R) (hs : Function.Surjective σ)
    {X Y : ModuleCat.{0} A} {D : ModuleCat.{0} R → Prop}

theorem zero_extensions (hd : subquotients D)
    (he : extensionsIn (fun _ ↦ True) D) :
    extensionsIn (killed σ) (overZero σ hs D) := by
  rintro X hx U ⟨hu,a⟩ ⟨hq,b⟩
  obtain ⟨V,⟨i⟩,⟨q⟩⟩ := exact_at_zero σ hs hx U hu hq
  refine ⟨hx,he _ trivial V ?_ ?_⟩
  · exact hd.1 (X := atZero σ hs _ hu) (Y := ModuleCat.of R V) i a
  · exact hd.1 (X := atZero σ hs _ hq) (Y := ModuleCat.of R (atZero σ hs X hx ⧸ V)) q.symm b

theorem zero_small (hz : ∀ X : ModuleCat.{0} R, Subsingleton X → D X)
    (X : ModuleCat.{0} A) (h : Subsingleton X) : overZero σ hs D X :=
  ⟨fun _ _ _ ↦ h.elim _ _,hz _ h⟩

end BMSZ.AC.Rees
