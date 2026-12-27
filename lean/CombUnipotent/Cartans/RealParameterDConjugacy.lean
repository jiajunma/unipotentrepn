import CombUnipotent.Cartans.RealParameterDAction

/-! # Real conjugacy classes of complete type D families -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
open CartanB.Langlands (Axis N)
open CartanB (unitSign Directions lattice Split Frame)
variable {t s r n : ℕ} {A B G : Type} [Fintype A]
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

instance : MulAction (N t s r A) (Parameter e o) where
  smul g x := realize e o (g • (realize e o).symm x)
  one_smul x := by
    change realize e o ((1 : N t s r A) • (realize e o).symm x) = _
    rw [one_smul,apply_symm_apply]
  mul_smul g h x := by
    change realize e o ((g*h) • (realize e o).symm x) =
      realize e o (g • (realize e o).symm (realize e o (h • (realize e o).symm x)))
    rw [symm_apply_apply,mul_smul]

theorem realize_real (o : Axis t s r A ≃ Fin n) (g : N t s r A) (v : Packet s r e) :
    g • realize e o v = realize e o (g • v) := by
  change realize e o (g • (realize e o).symm _) = _
  rw [symm_apply_apply]

theorem conjugate_iff (g : N t s r A) (x y : Parameter e o) :
    Conjugate g x y ↔ y = g • x := by
  obtain ⟨v,rfl⟩ := (realize e o).surjective x
  rw [realize_real]
  exact ⟨fun he ↦ he.unique (conjugate_realize o g v),
    fun he ↦ he.symm ▸ conjugate_realize o g v⟩

theorem commuting (g : N t s r A) (u : CartanSp.Cross B G) (x : Parameter e o) :
    u • (g • x) = g • (u • x) := by
  obtain ⟨v,rfl⟩ := (realize e o).surjective x
  rw [realize_real,realize_cross,realize_cross,realize_real,Packet.commuting]

abbrev Classes (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) :=
  MulAction.orbitRel.Quotient (N t s r A) (Parameter e o)

def point (x : Parameter e o) : Classes e o := Quotient.mk _ x

theorem same (x y : Parameter e o) :
    point x = point y ↔ ∃ g, Conjugate g y x := by
  rw [point,point,Quotient.eq]
  exact exists_congr fun g ↦ (eq_comm.trans (conjugate_iff g y x).symm)

private def move (u : CartanSp.Cross B G) : Classes e o → Classes e o :=
  Quotient.map (u • ·) (by
    rintro x y ⟨g,rfl⟩
    exact ⟨g,(commuting g u y).symm⟩)

instance : MulAction (CartanSp.Cross B G) (Classes e o) where
  smul := move
  one_smul := by rintro ⟨x⟩; exact congrArg point (one_smul (CartanSp.Cross B G) x)
  mul_smul := by rintro u w ⟨x⟩; exact congrArg point (mul_smul u w x)

def onPoints (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) :
    Point s r e ≃ Classes e o where
  toFun := Quotient.map (realize e o) (by
    rintro v z ⟨g,rfl⟩
    exact ⟨g,realize_real o g z⟩)
  invFun := Quotient.map (realize e o).symm (by
    rintro x y ⟨g,rfl⟩
    obtain ⟨v,rfl⟩ := (realize e o).surjective y
    exact ⟨g,by simp only [realize_real,symm_apply_apply]⟩)
  left_inv := by rintro ⟨v⟩; exact congrArg Packet.point ((realize e o).symm_apply_apply v)
  right_inv := by rintro ⟨x⟩; exact congrArg point ((realize e o).apply_symm_apply x)

theorem onPoints_action (o : Axis t s r A ≃ Fin n) (u : CartanSp.Cross B G) (x : Point s r e) :
    onPoints e o (u • x) = u • onPoints e o x := by
  obtain ⟨v⟩ := x
  exact congrArg point (realize_cross o u v).symm

theorem class_cross (u : CartanSp.Cross B G) (x y : Parameter e o) (h : Cross u x y) :
    point y = u • point x := congrArg point ((cross_iff _ _ _).mp h)

theorem class_fixed (o : Axis t s r A ≃ Fin n) (v : Packet s r e) (u : CartanSp.Cross B G) :
    u • point (realize e o v) = point (realize e o v) ↔
      ∃ g, Conjugate g (u • realize e o v) (realize e o v) :=
  eq_comm.trans (same (realize e o v) _)

end BMSZ.Counting.CartanD.Langlands
