import CombUnipotent.Cartans.RealMatrixMarkedClasses
import CombUnipotent.Cartans.RealFrameDIndex

/-! # Equivariance and the stabilizer for the orientation-preserving cross action -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable {ω : Volume C n}

variable [Fintype B] [Fintype G]

def Marked.cross (x : Marked ω e o) (u : Wreath.joint B G) : Marked ω e o :=
  ⟨x.group,x.place,u.val • x.param,flag_cross x.place o x.param u ω.b x.oriented⟩

theorem Marked.cross_preserves (x : Marked ω e o) (u : Wreath.joint B G) :
    (x.cross u).group = x.group ∧ Cross u.val x.param (x.cross u).param :=
  ⟨rfl,(cross_iff _ _ _).mpr rfl⟩

def cross (u : Wreath.joint B G) : Oriented ω e o → Oriented ω e o :=
  Quotient.map (fun x ↦ x.cross u) (fun _ _ h ↦ (related_iff _ _).mpr
    (congrArg (u.val • ·) ((related_iff _ _).mp h)))

theorem classify_cross (x : Oriented ω e o) (u : Wreath.joint B G) :
    classify (cross u x) = u.val • classify x := by
  obtain ⟨m⟩ := x
  rfl

instance : MulAction (Wreath.joint B G) (Oriented ω e o) where
  smul := cross
  one_smul x := classify_injective (by
    change classify (cross 1 x) = _
    rw [classify_cross,Subgroup.coe_one,one_smul])
  mul_smul u v x := classify_injective
    (by
      change classify (cross (u*v) x) = classify (cross u (cross v x))
      rw [classify_cross,classify_cross,classify_cross,Subgroup.coe_mul,mul_smul])

theorem classify_action (x : Oriented ω e o) (u : Wreath.joint B G) :
    classify (u • x) = u.val • classify x := classify_cross _ _

theorem marked_fixed (x : Marked ω e o) (u : Wreath.joint B G) :
    u.val • point x.param = point x.param ↔ Related (x.cross u) x :=
  (related_iff (x.cross u) x).symm

abbrev RealOrbits (ω : Volume C n) (e : B ⊕ G ≃ Merged t s r A)
    (o : Axis t s r A ≃ Fin n) :=
  MulAction.orbitRel.Quotient (Wreath.joint B G) (Oriented ω e o)

def orbitEquiv [FiniteDimensional ℂ V] (he : C.ε = 1) (hd : C.d = 1)
    (a : Place C H t s r A) :
    RealOrbits ω e o ≃ ParameterOrbits e o := by
  refine Quotient.congr (classesEquiv he hd a) ?_
  intro x y
  apply exists_congr
  intro u
  change u • y = x ↔ u.val • classify y = classify x
  rw [← classify_action,classify_injective.eq_iff]

end BMSZ.Counting.RealMatrix.TypeDModel
