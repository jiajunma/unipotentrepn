import CombUnipotent.AC.OrbitPoint

/-! # Evaluation of the coordinate algebra inside an operator ring
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (x : B →ₐ[k] k)

/-- The functions taking the value one, viewed as operators. -/
def denominators : Submonoid R where
  carrier := {r | ∃ b : B, x b = 1 ∧ ι b = r}
  one_mem' := ⟨1, map_one x, map_one ι⟩
  mul_mem' := by
    rintro _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    exact ⟨b*c, by rw [map_mul, hb, hc, mul_one], map_mul ι _ _⟩

theorem commute_at : ∀ r ∈ denominators ι x, ∀ s ∈ denominators ι x, Commute r s := by
  rintro _ ⟨b,_,rfl⟩ _ ⟨c,_,rfl⟩
  show ι b * ι c = ι c * ι b
  rw [← map_mul, ← map_mul, mul_comm]

/-- Finiteness is over the coordinate algebra, even when the group
action makes the whole operator ring noncommutative. -/
def finiteOver (X : ModuleCat.{0} R) : Prop :=
  letI := Module.compHom X ι.toRingHom
  Module.Finite B X

end BMSZ.AC.Orbit
