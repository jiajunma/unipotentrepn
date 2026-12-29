import CombUnipotent.AC.OrbitImage

/-! # Zero modules have zero index contributions
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {S : ModuleCat.{0} R → Prop}
    (hz : ∀ (X : ModuleCat.{0} R), Subsingleton X → S X)
    {M : Type} [AddCommGroup M] [Module R M]

include hz in
theorem value_trivial {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    (h : additive S v) (X : ModuleCat.{0} R) (hx : Subsingleton X) :
    v X = 0 := by
  letI := hx
  have ht := h.2 X (hz X hx) (⊤ : Submodule R X)
  have a : v (ModuleCat.of R (⊤ : Submodule R X)) = v X := h.1 Submodule.topEquiv
  have b : v (ModuleCat.of R (X ⧸ (⊤ : Submodule R X))) = v X :=
    h.1 (LinearEquiv.ofSubsingleton _ _)
  rw [a, b] at ht
  exact left_eq_add.mp ht

end BMSZ.AC.Orbit
