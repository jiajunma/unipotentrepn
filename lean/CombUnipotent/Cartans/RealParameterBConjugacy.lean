import CombUnipotent.Cartans.RealParameterBAction
import CombUnipotent.Cartans.BCross

/-! # Real conjugacy classes and the Weyl action on type B families -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t s r : ℕ} {A B G : Type} [Fintype A] {e : B ⊕ G ≃ Axis t s r A}
  {d : ChoiceOfRoots t s r A}

instance : MulAction (N t s r A) (Parameter e d) where
  smul g x := realize e d (g • (realize e d).symm x)
  one_smul x := by
    change realize e d ((1 : N t s r A) • (realize e d).symm x) = _
    rw [one_smul,apply_symm_apply]
  mul_smul g h x := by
    change realize e d ((g*h) • (realize e d).symm x) =
      realize e d (g • (realize e d).symm (realize e d (h • (realize e d).symm x)))
    rw [symm_apply_apply,mul_smul]

theorem realize_real (d : ChoiceOfRoots t s r A) (g : N t s r A) (v : Frame e) :
    g • realize e d v = realize e d (g • v) := by
  change realize e d (g • (realize e d).symm _) = _
  rw [symm_apply_apply]

theorem conjugate_iff (h : Covariant d) (g : N t s r A) (x y : Parameter e d) :
    Conjugate g x y ↔ y = g • x := by
  obtain ⟨v,rfl⟩ := (realize e d).surjective x
  rw [realize_real]
  exact ⟨fun he ↦ he.unique (conjugate_realize h g v),
    fun he ↦ he.symm ▸ conjugate_realize h g v⟩

theorem commuting (g : N t s r A) (u : IntegralWeyl B G) (x : Parameter e d) :
    u • (g • x) = g • (u • x) := by
  obtain ⟨v,rfl⟩ := (realize e d).surjective x
  rw [realize_real,realize_cross,realize_cross,realize_real,Frame.commuting]

abbrev Classes (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) :=
  MulAction.orbitRel.Quotient (N t s r A) (Parameter e d)

def point (x : Parameter e d) : Classes e d := Quotient.mk _ x

theorem same (h : Covariant d) (x y : Parameter e d) :
    point x = point y ↔ ∃ g, Conjugate g y x := by
  rw [point,point,Quotient.eq]
  exact exists_congr fun g ↦ (eq_comm.trans (conjugate_iff h g y x).symm)

private def move (u : IntegralWeyl B G) : Classes e d → Classes e d :=
  Quotient.map (u • ·) (by
    rintro x y ⟨g,rfl⟩
    exact ⟨g,(commuting g u y).symm⟩)

instance : MulAction (IntegralWeyl B G) (Classes e d) where
  smul := move
  one_smul := by rintro ⟨x⟩; exact congrArg point (one_smul (IntegralWeyl B G) x)
  mul_smul := by rintro u w ⟨x⟩; exact congrArg point (mul_smul u w x)

def onPoints (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) :
    CrossPoint e ≃ Classes e d where
  toFun := Quotient.map (realize e d) (by
    rintro v z ⟨g,rfl⟩
    exact ⟨g,realize_real d g z⟩)
  invFun := Quotient.map (realize e d).symm (by
    rintro x y ⟨g,rfl⟩
    obtain ⟨v,rfl⟩ := (realize e d).surjective y
    exact ⟨g,by simp only [realize_real,symm_apply_apply]⟩)
  left_inv := by rintro ⟨v⟩; exact congrArg Frame.point ((realize e d).symm_apply_apply v)
  right_inv := by rintro ⟨x⟩; exact congrArg point ((realize e d).apply_symm_apply x)

theorem onPoints_action (d : ChoiceOfRoots t s r A) (u : IntegralWeyl B G) (x : CrossPoint e) :
    onPoints e d (u • x) = u • onPoints e d x := by
  obtain ⟨v⟩ := x
  exact congrArg point (realize_cross d u v).symm

theorem class_cross (u : IntegralWeyl B G) (x y : Parameter e d) (h : Cross u x y) :
    point y = u • point x := congrArg point ((cross_iff _ _ _).mp h)

theorem class_fixed (h : Covariant d) (v : Frame e) (u : IntegralWeyl B G) :
    u • point (realize e d v) = point (realize e d v) ↔
      ∃ g, Conjugate g (u • realize e d v) (realize e d v) :=
  eq_comm.trans (same h (realize e d v) _)

end BMSZ.Counting.CartanB.Langlands
