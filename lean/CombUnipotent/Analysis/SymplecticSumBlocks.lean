import CombUnipotent.Analysis.SymplecticSumAlignment

/-! # Block diagonal elements act separately after the compact change of frame -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}

namespace OrthogonalSum
open CompactFrame

variable {l m n : ℕ} (A : Kernel.Orth l m n)

variable (d : OrthogonalSum D Q R) [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
  [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W]
  (a : P.IsHoweDual Q) (b : R.IsHoweDual P) (c : D.IsHoweDual P)

variable (F : Adapted (P.howeSpace Q a) l) (J : Adapted (R.howeSpace P b) m)
  (K : Adapted (D.howeSpace P c) n)


omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W] in
include a in
theorem injective : Function.Injective (d.combine (P := P)) := by
  rintro ⟨f,g⟩ ⟨u,v⟩ h
  apply Prod.ext
  · apply (P.swapEquiv Q a).injective
    ext y
    have he := DFunLike.congr_fun h (d.e.symm (y,0))
    rw [apply,apply,d.e.apply_symm_apply] at he
    simpa only [map_zero,add_zero] using! he
  · ext z
    have he := DFunLike.congr_fun h (d.e.symm (0,z))
    rw [apply,apply,d.e.apply_symm_apply] at he
    simpa only [map_zero,zero_add] using! he

variable (k : CompactFrame.K n)

def Aligned :=
  ∀ x, K.vec (U k x) = d.combine (P := P) (F.vec (leftPart A x),J.vec (rightPart A x))

theorem parts {r : D.realGroup} {p : Q.realGroup} {q : R.realGroup}
    (hs : d.Diagonal r p q) (s : P.realGroup) (x : Phase n)
    (hk : Aligned A d a b c F J K k) :
    let z := (U k).symm (K.act (pair c r s) (U k x))
    leftPart A z = F.act (pair a s p) (leftPart A x) ∧
      rightPart A z = J.act (pair b q s) (rightPart A x) := by
  intro z
  have he := (hk z).symm
  rw [show U k z = K.act (pair c r s) (U k x) from (U k).apply_symm_apply _,
    K.act_vec,hk x] at he
  change _ = howeAction (r.val,s.val) _ at he
  rw [d.equivariant _ _ hs s] at he
  have hc := d.injective a he
  constructor
  · apply F.injective
    rw [F.act_vec]
    exact congrArg Prod.fst hc
  · apply J.injective
    rw [J.act_vec]
    exact congrArg Prod.snd hc

end OrthogonalSum
end BMSZ.Analysis.Symplectic
