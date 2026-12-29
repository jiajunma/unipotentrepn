import CombUnipotent.LeviExtension.EffectiveEntry
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Specializing an algebra-valued matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {S T X : Type} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
  [Ring X] [Algebra ℂ X]

def specialize (X : Type) [Ring X] [Algebra ℂ X] (p : S →ₐ[ℂ] T) :
    S ⊗[ℂ] X →ₐ[ℂ] T ⊗[ℂ] X :=
  Algebra.TensorProduct.map p (AlgHom.id ℂ X)

theorem read_specialize (p : S →ₐ[ℂ] T) (l : Dual ℂ X) (u : S ⊗[ℂ] X) :
    read l (specialize X p u) = p (read l u) := by
  induction u with
  | tmul a x =>
    change read l (p a ⊗ₜ[ℂ] x) = _
    rw [read_pure,read_pure,map_smul]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

def atCharacter (X : Type) [Ring X] [Algebra ℂ X] (p : S →ₐ[ℂ] ℂ) :
    S ⊗[ℂ] X →ₐ[ℂ] X :=
  (Algebra.TensorProduct.lid ℂ X).toAlgHom.comp (specialize X p)

theorem read_at (p : S →ₐ[ℂ] ℂ) (l : Dual ℂ X) (u : S ⊗[ℂ] X) :
    p (read l u) = l (atCharacter X p u) := by
  induction u with
  | tmul a x =>
    change _ = l (p a • x)
    rw [read_pure,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

end BMSZ.Theory.LeviExtension.Effective
