import CombUnipotent.Cartans.RealParameterSpChamber
import CombUnipotent.Cartans.SpLines

/-! # The real conjugacy relation and commuting action on parameter families -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}
variable [Fintype A] {m : Bool} {e : B ⊕ G ≃ Axis t k A} {d : Roots t k A}

instance : MulAction (N t k A) (Param m e d) where
  smul g x := realize m e d (g • (realize m e d).symm x)
  one_smul x := by
    change realize m e d ((1 : N t k A) • (realize m e d).symm x) = _
    rw [one_smul,apply_symm_apply]
  mul_smul g h x := by
    change realize m e d ((g*h) • (realize m e d).symm x) =
      realize m e d (g • (realize m e d).symm (realize m e d (h • (realize m e d).symm x)))
    rw [symm_apply_apply,mul_smul]

theorem realize_real (d : Roots t k A) (g : N t k A) (v : ParameterFrame m e) :
    g • realize m e d v = realize m e d (g • v) := by
  change realize m e d (g • (realize m e d).symm _) = _
  rw [symm_apply_apply]

theorem conjugate_iff (h : Covariant d) (g : N t k A) (x y : Param m e d) :
    Conjugate g x y ↔ y = g • x := by
  obtain ⟨v,rfl⟩ := (realize m e d).surjective x
  rw [realize_real]
  exact ⟨fun he ↦ he.unique (conjugate_realize h g v),
    fun he ↦ he.symm ▸ conjugate_realize h g v⟩

theorem commuting (g : N t k A) (u : CartanSp.Cross B G) (x : Param m e d) :
    u • (g • x) = g • (u • x) := by
  obtain ⟨v,rfl⟩ := (realize m e d).surjective x
  rw [realize_real,realize_cross,realize_cross,realize_real,ParameterFrame.commuting]

abbrev Classes (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) :=
  MulAction.orbitRel.Quotient (N t k A) (Param m e d)

def point (x : Param m e d) : Classes m e d := Quotient.mk _ x

theorem same (h : Covariant d) (x y : Param m e d) :
    point x = point y ↔ ∃ g, Conjugate g y x := by
  rw [point,point,Quotient.eq]
  exact exists_congr fun g ↦ (eq_comm.trans (conjugate_iff h g y x).symm)

private def move (u : CartanSp.Cross B G) : Classes m e d → Classes m e d :=
  Quotient.map (u • ·) (by
    rintro x y ⟨g,rfl⟩
    exact ⟨g,(commuting g u y).symm⟩)

instance : MulAction (CartanSp.Cross B G) (Classes m e d) where
  smul := move
  one_smul := by rintro ⟨x⟩; exact congrArg point (one_smul (CartanSp.Cross B G) x)
  mul_smul := by rintro u w ⟨x⟩; exact congrArg point (mul_smul u w x)

def onPoints (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) :
    Point m e ≃ Classes m e d where
  toFun := Quotient.map (realize m e d) (by
    rintro v z ⟨g,rfl⟩
    exact ⟨g,realize_real d g z⟩)
  invFun := Quotient.map (realize m e d).symm (by
    rintro x y ⟨g,rfl⟩
    obtain ⟨v,rfl⟩ := (realize m e d).surjective y
    exact ⟨g,by simp only [realize_real,symm_apply_apply]⟩)
  left_inv := by rintro ⟨v⟩; exact congrArg ParameterFrame.point ((realize m e d).symm_apply_apply v)
  right_inv := by rintro ⟨x⟩; exact congrArg point ((realize m e d).apply_symm_apply x)

theorem onPoints_action (d : Roots t k A) (u : CartanSp.Cross B G) (x : Point m e) :
    onPoints m e d (u • x) = u • onPoints m e d x := by
  obtain ⟨v⟩ := x
  exact congrArg point (realize_cross d u v).symm

theorem class_cross (u : CartanSp.Cross B G) (x y : Param m e d) (h : Cross u x y) :
    point y = u • point x := congrArg point ((cross_iff _ _ _).mp h)

theorem class_fixed (h : Covariant d) (v : ParameterFrame m e) (u : CartanSp.Cross B G) :
    u • point (realize m e d v) = point (realize m e d v) ↔
      ∃ g, Conjugate g (u • realize m e d v) (realize m e d v) :=
  eq_comm.trans (same h (realize m e d v) _)

end BMSZ.Counting.CartanSp.Langlands
