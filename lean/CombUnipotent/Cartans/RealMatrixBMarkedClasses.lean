import CombUnipotent.Cartans.RealMatrixBMarkedConjugacy

/-! # Equivariant classification of odd orthogonal parameters on the original space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable {e : B ⊕ G ≃ Axis t s r A} {o : Axis t s r A ≃ Fin n}

variable [FiniteDimensional ℂ V]

def relation (C : ClassicalSpace V) (pos : Bool) (e : B ⊕ G ≃ Axis t s r A)
    (o : Axis t s r A ≃ Fin n) : Setoid (Marked C pos e o) where
  r := Marked.Related
  iseqv := ⟨fun _ ↦ (related_equiv _ _).mpr rfl,
    fun h ↦ (related_equiv _ _).mpr ((related_equiv _ _).mp h).symm,
    fun h k ↦ (related_equiv _ _).mpr
      (((related_equiv _ _).mp h).trans ((related_equiv _ _).mp k))⟩

abbrev Actual (C : ClassicalSpace V) (pos : Bool) (e : B ⊕ G ≃ Axis t s r A)
    (o : Axis t s r A ≃ Fin n) := Quotient (relation C pos e o)

def classify : Actual C pos e o → Classes e (Chamber.roots o pos) :=
  Quotient.lift (fun m ↦ point m.param) (fun _ _ ↦ (related_equiv _ _).mp)

theorem classify_injective : Function.Injective (classify (C := C) (pos := pos) (e := e) (o := o)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quotient.sound ((related_equiv _ _).mpr h)

def classesEquiv (a : Place C H t s r A pos) :
    Actual C pos e o ≃ Classes e (Chamber.roots o pos) :=
  Equiv.ofBijective classify ⟨classify_injective,by
    rintro ⟨z⟩
    exact ⟨Quotient.mk _ ⟨H,a,z⟩,rfl⟩⟩

def Marked.cross (x : Marked C pos e o) (u : IntegralWeyl B G) : Marked C pos e o :=
  ⟨x.group,x.place,u • x.param⟩

def cross (u : IntegralWeyl B G) : Actual C pos e o → Actual C pos e o :=
  Quotient.map (fun x ↦ x.cross u) (fun _ _ h ↦ (related_equiv _ _).mpr
    (congrArg (u • ·) ((related_equiv _ _).mp h)))

theorem classify_cross (x : Actual C pos e o) (u : IntegralWeyl B G) :
    classify (cross u x) = u • classify x := by
  obtain ⟨m⟩ := x
  rfl

instance : MulAction (IntegralWeyl B G) (Actual C pos e o) where
  smul := cross
  one_smul x := classify_injective (by
    change classify (cross 1 x) = _
    rw [classify_cross,one_smul])
  mul_smul u v x := classify_injective (by
    change classify (cross (u*v) x) = classify (cross u (cross v x))
    rw [classify_cross,classify_cross,classify_cross,mul_smul])

theorem classify_action (x : Actual C pos e o) (u : IntegralWeyl B G) :
    classify (u • x) = u • classify x := classify_cross _ _

theorem return_iff (x : Marked C pos e o) (u : IntegralWeyl B G) :
    u ∈ Stab x.param ↔ (x.cross u).Related x := (related_equiv (x.cross u) x).symm

end BMSZ.Counting.RealMatrix.TypeBModel
