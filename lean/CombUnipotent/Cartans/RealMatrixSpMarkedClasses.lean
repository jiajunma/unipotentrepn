import CombUnipotent.Cartans.RealMatrixSpMarkedConjugacy

/-! # The cross action on families over actual symplectic subgroups -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum Standard CartanSp CartanSp.Langlands
variable {t k n : ℕ} {A B G : Type} [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {m : Bool}

variable {e : B ⊕ G ≃ Axis t k A} {o : Axis t k A ≃ Fin n}

def relation (C : ClassicalSpace V) (m : Bool) (e : B ⊕ G ≃ Axis t k A)
    (o : Axis t k A ≃ Fin n) : Setoid (Marked C m e o) where
  r := Marked.Related
  iseqv := ⟨fun _ ↦ (Marked.related_equiv _ _).mpr rfl,
    fun h ↦ (Marked.related_equiv _ _).mpr ((Marked.related_equiv _ _).mp h).symm,
    fun h k ↦ (Marked.related_equiv _ _).mpr
      (((Marked.related_equiv _ _).mp h).trans ((Marked.related_equiv _ _).mp k))⟩

abbrev Actual (C : ClassicalSpace V) (m : Bool) (e : B ⊕ G ≃ Axis t k A)
    (o : Axis t k A ≃ Fin n) := Quotient (relation C m e o)

def classify : Actual C m e o → Classes m e (fromSpace o) :=
  Quotient.lift (fun m ↦ point m.param) (fun _ _ ↦ (Marked.related_equiv _ _).mp)

theorem classify_injective : Function.Injective (classify (C := C) (m := m) (e := e) (o := o)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quotient.sound ((Marked.related_equiv _ _).mpr h)

def classesEquiv (a : Standard.Position C H (Chart.realSympl t k A)) :
    Actual C m e o ≃ Classes m e (fromSpace o) :=
  Equiv.ofBijective classify ⟨classify_injective,by
    rintro ⟨z⟩
    exact ⟨Quotient.mk _ ⟨H,a,z⟩,rfl⟩⟩

def Marked.cross (x : Marked C m e o) (u : CartanSp.Cross B G) : Marked C m e o :=
  ⟨x.group,x.place,u • x.param⟩

def cross (u : CartanSp.Cross B G) : Actual C m e o → Actual C m e o :=
  Quotient.map (fun x ↦ x.cross u) (fun _ _ h ↦ (Marked.related_equiv _ _).mpr
    (congrArg (u • ·) ((Marked.related_equiv _ _).mp h)))

theorem classify_cross (x : Actual C m e o) (u : CartanSp.Cross B G) :
    classify (cross u x) = u • classify x := by
  obtain ⟨m⟩ := x
  rfl

instance : MulAction (CartanSp.Cross B G) (Actual C m e o) where
  smul := cross
  one_smul x := classify_injective (by
    change classify (cross 1 x) = _
    rw [classify_cross,one_smul])
  mul_smul u v x := classify_injective (by
    change classify (cross (u*v) x) = classify (cross u (cross v x))
    rw [classify_cross,classify_cross,classify_cross,mul_smul])

theorem classify_action (x : Actual C m e o) (u : CartanSp.Cross B G) :
    classify (u • x) = u • classify x := classify_cross _ _

theorem return_iff (x : Marked C m e o) (u : CartanSp.Cross B G) :
    u ∈ Stab x.param ↔ (x.cross u).Related x := (Marked.related_equiv (x.cross u) x).symm

end BMSZ.Counting.RealMatrix.TypeSpModel
