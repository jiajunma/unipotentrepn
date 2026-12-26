import CombUnipotent.CrossAction.Ordinary
import CombUnipotent.Specht.TypeACell

/-! # Type A Cartans in Counting Propositions 7.1 to 7.3 -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

/-- A single term before summation over Cartans. -/
structure Inducer (n : ℕ) where
  K : Type
  [group : Group K]
  [finite : Finite K]
  incl : K →* Perm (Fin n)
  inj : Function.Injective incl
  χ : K →* ℂ
  quadratic (g : K) : χ g * χ g = 1

attribute [instance] Inducer.group Inducer.finite

theorem perm_injective (e : Fin n ⊕ Fin z ≃ Fin m) : Function.Injective (permBlock e) := by
  intro x y h
  refine Prod.ext (Equiv.ext fun i ↦ Sum.inl.inj (e.injective ?_))
    (Equiv.ext fun j ↦ Sum.inr.inj (e.injective ?_))
  · rw [← perm_left,← perm_left,h]
  · rw [← perm_right,← perm_right,h]

namespace Inducer
variable (S : Inducer n)

def core (t : ℕ) (eps : Bool) : Inducer (2*t) where
  K := SignedPerm (Fin t)
  incl := Matching.inclusion (Matching.letters t)
  inj := Matching.inclusion_injective _
  χ := if eps then parity else 1
  quadratic g := by cases eps <;> simp

def add (col : Bool) (e : Fin n ⊕ Fin z ≃ Fin m) : Inducer m where
  K := S.K × Perm (Fin z)
  incl := (permBlock e).comp (S.incl.prodMap (MonoidHom.id _))
  inj := by
    intro x y h
    have he := perm_injective e h
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    exact Prod.ext (S.inj hx) hy
  χ := (S.χ.comp (MonoidHom.fst _ _)) * ((ordinary col).comp (MonoidHom.snd _ _))
  quadratic g := by
    change S.χ g.1 * ordinary col g.2 * (S.χ g.1 * ordinary col g.2) = 1
    rw [mul_mul_mul_comm,S.quadratic,ordinary_sq,one_mul]

def rep := ind S.incl (characterLine S.χ)

def mult (p : Nat.Partition n) : ℕ := inducedMultiplicity S.incl S.χ (young p)

theorem hom (p : Nat.Partition n) :
    finrank ℂ ((young p).IntertwiningMap S.rep) = S.mult p := by
  rw [hom_symm]
  exact (Rep.homLinearEquiv (Rep.ind S.incl (Rep.of (characterLine S.χ)))
    (Rep.of (young p))).finrank_eq.symm

end Inducer

end BMSZ.Counting.Symmetric
