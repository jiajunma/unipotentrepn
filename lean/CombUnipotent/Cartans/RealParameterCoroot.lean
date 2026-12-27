import CombUnipotent.Cartans.RealParameterRootTest

/-! # Coroot forms on the adjoint lattice -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {I : Type} {s : Analysis.Kind}

def axisValue (i : I) : (I → ℤ) →+ ℂ where
  toFun x := x i
  map_zero' := by simp
  map_add' _ _ := by simp

def coroot (a : Root s I) : (I → ℤ) →+ ℂ :=
  match a.val with
  | .inl (i,j,p) => if p then axisValue i + axisValue j else axisValue i - axisValue j
  | .inr i => if s = .B then axisValue i + axisValue i else axisValue i

def rootInclusion (s : Analysis.Kind) (I : Type) : rootSpan s I →+ (I → ℤ) :=
  (rootSpan s I).subtype.toAddMonoidHom

theorem pairing (a : Root s I) : coroot a (rootInclusion s I (root a)) = 2 := by
  change coroot a (vector a) = 2
  obtain ⟨⟨i,j,p⟩|i,h⟩ := a
  · change i ≠ j at h
    cases p <;> norm_num [vector,coroot,difference,axis,axisValue,Pi.single_apply,h,Ne.symm h]
  · by_cases hb : s = .B <;> norm_num [vector,coroot,axis,axisValue,hb]

end BMSZ.Counting.RealTorus.Coherent.Signed
