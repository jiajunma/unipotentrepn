import CombUnipotent.Cartans.RealTorusDimension
import CombUnipotent.Cartans.RealMatrixDerivative

/-! # Diagonal Lie algebras for each even and odd orthogonal block type -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change RealTorus Lines Sum
variable {t s r : ℕ} {A : Type}

def flip (v : Tangent t s r A) : Tangent t s r A :=
  ⟨fun i ↦ -conj (v.val i),by
    refine ⟨fun i ↦ ?_,fun k ↦ ?_,fun a ↦ ?_⟩
    · simp only [v.property.1]
    · exact congrArg (fun x ↦ -conj x) (v.property.2.1 _)
    · simp only [v.property.2.2,map_neg]⟩

def evenData (t s r : ℕ) (A : Type) :
    Diagonal (paired t s r A) (Tangent t s r A) where
  value :=
    { toFun := signed
      map_add' x y := by
        funext ⟨i,b⟩
        cases b <;> simp [signed,add_comm]
      map_smul' c x := by
        funext ⟨i,b⟩
        cases b <;> simp [signed] }
  inj x y h := Subtype.ext (funext fun i ↦ congrFun h (i,false))
  skew v := by rintro ⟨i,_|_⟩ <;> simp [signed,paired]
  real := signed_real
  stable v := by
    refine ⟨flip v,?_⟩
    rintro ⟨i,_|_⟩ <;> simp [signed,flip]

namespace Diagonal
variable {I U : Type} {D : FormData I} [AddCommGroup U] [Module ℝ U]

def adjoin (F : Diagonal D U) (positive : Bool) : Diagonal (D.adjoin positive) U where
  value :=
    { toFun v := Sum.elim (F.value v) (fun _ ↦ 0)
      map_add' x y := by ext (i|i) : 1 <;> simp
      map_smul' c x := by ext (i|i) : 1 <;> simp }
  inj x y h := F.inj (funext fun i ↦ congrFun h (inl i))
  skew v := by
    rintro (i|i)
    · exact F.skew v i
    · change (0 : ℂ) = -0
      simp
  real v := by
    rintro (i|i)
    · exact F.real v i
    · exact (map_zero _).symm
  stable v := by
    obtain ⟨w,hw⟩ := F.stable v
    refine ⟨w,?_⟩
    rintro (i|i)
    · exact hw i
    · change (0 : ℂ) = -conj 0
      simp
end Diagonal

def oddData (t s r : ℕ) (A : Type) (positive : Bool) :
    Diagonal (odd t s r A positive) (Tangent t s r A) :=
  (evenData t s r A).adjoin positive

end BMSZ.Counting.RealMatrix.Regular
