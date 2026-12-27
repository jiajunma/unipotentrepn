import CombUnipotent.Analysis.HeisenbergRotation

/-! # Calculus of unitary Heisenberg implementers -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Implementer

variable (T S : Implementer l)

def trans : Implementer l where
  op := T.op.trans S.op
  sym := T.sym.trans S.sym
  iso u v := (S.iso _ _).trans (T.iso u v)
  cov a u := by
    change S.op (T.op (rho a u)) = _
    rw [T.cov,S.cov]
    rfl

def undo : Implementer l where
  op := T.op.symm
  sym := T.sym.symm
  iso u v := by simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (T.iso (T.op.symm u) (T.op.symm v)).symm
  cov a u := by
    apply T.op.injective
    rw [T.cov,MulEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]

theorem projective (h : ∀ a, T.sym a = S.sym a) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u, T.op u = ζ • S.op u := by
  let R := T.trans S.undo
  have hc (a : Point l) (u : Model l) : R.op (rho a u) = rho a (R.op u) := by
    rw [R.cov,show R.sym a = a from (congrArg S.sym.symm (h a)).trans (S.sym.symm_apply_apply a)]
  obtain ⟨ζ,hζ,hz⟩ := commutant R.op.toContinuousLinearMap R.iso hc
  refine ⟨ζ,hζ,fun u ↦ ?_⟩
  have h' := hz u
  change S.op.symm (T.op u) = ζ • u at h'
  simpa using congrArg S.op h'

end Implementer

end BMSZ.Analysis.Heisenberg
