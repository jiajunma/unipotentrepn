import CombUnipotent.Cartans.RealParameterQ

/-! # Uniqueness of the whole character family for a quaternionic chart -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}
variable {axial : Bool} {e : B ⊕ G ≃ I t s r} {d : Roots t s r}

structure Param (axial : Bool) (e : B ⊕ G ≃ I t s r) (d : Roots t s r) where
  chart : SignedPerm (I t s r)
  family : Gamma (lattice e chart) (baseWeight axial e d chart)

theorem trivial_sign (c : ComponentChar (Fin 0)) (a : Fin 0 → ℤˣ) : c a = 1 := by
  rw [Subsingleton.elim a 1,map_one]

theorem sign_unique (c c' : ComponentChar (Fin 0)) : c = c' :=
  MonoidHom.ext fun a ↦ (trivial_sign c a).trans (trivial_sign c' a).symm

theorem Param.valid (x : Param axial e d) : Directions.Colors (residue e x.chart) :=
  (admissible axial e d x.chart).mp x.family.admissible

@[ext] theorem Param.ext {x y : Param axial e d} (h : x.chart = y.chart) : x = y := by
  obtain ⟨q,f⟩ := x
  obtain ⟨r,g⟩ := y
  change q = r at h
  subst r
  exact congrArg (Param.mk q) ((Gamma.components _ f.admissible).injective (sign_unique _ _))

def realize (axial : Bool) (e : B ⊕ G ≃ I t s r) (d : Roots t s r) :
    {q : SignedPerm (I t s r) // Directions.Colors (residue e q)} ≃ Param axial e d where
  toFun q := ⟨q.val,(Gamma.components _ ((admissible axial e d q.val).mpr q.property)).symm 1⟩
  invFun x := ⟨x.chart,x.valid⟩
  left_inv _ := rfl
  right_inv _ := Param.ext rfl

end BMSZ.Counting.CartanQ.Langlands
