import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Analysis.IntegralFockRotate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Lifting a compact unitary matrix through either determinant sheet -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000

/-- A unitary matrix preserving the signed form lifts even for a zero-dimensional axis. -/
theorem compact_lift {g : GroupLabel} (M : Sq g) (h : Signature.Unitary g M) (hu : Mᴴ * M = 1) :
  ∃ k : compactPart g, projection g (includeCompact g k) = M := by
  have hinv : M * Mᴴ = 1 := by
    rw [mul_eq_one_comm]
    exact hu
  let u : (Sq g)ˣ := ⟨M, Mᴴ, hinv, hu⟩
  have hdet : M.det ≠ 0 := by
    intro hzero
    have hd := congrArg (fun N : Sq g => N.det) hu
    rw [Matrix.det_mul, hzero, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  by_cases hg : g.1
  · have hsqrt : ∃ z : ℂ, z ^ 2 = M.det := by
      apply IsAlgClosed.exists_pow_nat_eq
      all_goals norm_num
    obtain ⟨z, hz⟩ := hsqrt
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hdet
      rw [← hz, hz0]
      norm_num
    let v : ℂˣ := Units.mk0 z hz0
    let x : Signature.group g := ⟨(u, v), by
      change Signature.Unitary g u.val ∧ Phase g u.val v.val
      refine ⟨h, ?_⟩
      simpa [Phase, hg, u, v] using hz⟩
    obtain ⟨k, hk⟩ := in_compact_part x hu
    refine ⟨k, ?_⟩
    rw [← hk]
    rfl
  · let x : Signature.group g := ⟨(u, 1), by
      change Signature.Unitary g u.val ∧ Phase g u.val (1 : ℂˣ).val
      refine ⟨h, ?_⟩
      simp [Phase, hg]⟩
    obtain ⟨k, hk⟩ := in_compact_part x hu
    refine ⟨k, ?_⟩
    rw [← hk]
    rfl

/-- Passing to the signature axes preserves the two metric conditions. -/
theorem reindex_lift {g : GroupLabel} {n : ℕ} (e : Fin n ≃ Axis g) (M : Matrix (Fin n) (Fin n) ℂ)
    (hb : Respects (positive g ∘ e) M) (hu : Mᴴ * M = 1) :
  Respects (positive g) (Matrix.reindex e e M) ∧
        (Matrix.reindex e e M)ᴴ * Matrix.reindex e e M = 1 := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    change M (e.symm i) (e.symm j) = 0
    apply hb (e.symm i) (e.symm j)
    simpa [Function.comp_def] using hij
  · change Matrix.reindexAlgEquiv ℂ ℂ e (Mᴴ) *
      Matrix.reindexAlgEquiv ℂ ℂ e M = 1
    rw [← map_mul, hu, map_one]

end BMSZ.AC.TypeA.HomNull
