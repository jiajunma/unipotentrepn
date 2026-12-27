import CombUnipotent.Theory.CentralFixed

/-! # Even and odd identities for an intertwiner on the special orthogonal group -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist

namespace Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a b c : T.A}

/-- A continuous map on the two actual representatives. -/
abbrev Map (T : Tower) (s : Kind) (z : Signs) (a b : T.A) :=
  (T.rep s z a).V →L[ℂ] (T.rep s z b).V

def Even (u : Position C S s z) (f : Map T s z a b) :=
  ∀ g, S.det g = 1 → ∀ x, f (u.action a g x) = u.action b g (f x)

def Odd (u : Position C S s z) (f : Map T s z a b) :=
  ∀ g, S.det g = -1 → ∀ x, f (u.action a g x) = -u.action b g (f x)

theorem sign (g : S.G) : S.det g = 1 ∨ S.det g = -1 :=
  sq_eq_one_iff.mp (by rw [sq,FinalTwist.square])

theorem mul (g k : S.G) : S.det (g*k) = S.det g * S.det k :=
  map_mul (determinant S).val g k

theorem inv (g : S.G) : S.det g⁻¹ = S.det g := by
  calc
    _ = S.det g⁻¹ * (S.det g * S.det g) := by rw [FinalTwist.square,mul_one]
    _ = _ := by
      rw [← mul_assoc,← mul,inv_mul_cancel]
      change (determinant S).val 1 * _ = _
      rw [map_one,one_mul]

theorem act_mul (u : Position C S s z) (a : T.A) (g k : S.G) x :
    u.action a (g*k) x = u.action a g (u.action a k x) := by rw [map_mul]; rfl

theorem act_one (u : Position C S s z) (a : T.A) x :
    u.action a 1 x = x := by rw [map_one]; rfl

/-- Transport the map by a representative of the other component. -/
def other (u : Position C S s z) (r : S.G) (f : Map T s z a b) : Map T s z a b :=
  (u.action b r).comp (f.comp (u.action a r⁻¹))

theorem other_apply (u : Position C S s z) (r : S.G) (f : Map T s z a b) x :
    other u r f x = u.action b r (f (u.action a r⁻¹ x)) := rfl

end Orthogonal

end BMSZ.Theory
