import CombUnipotent.Howe.OneSign

/-!
# The nonidentity orthogonal sign reverses the phase

A one-dimensional source acts on the Howe space by scalar
multiplication. The real adapted frame transports this action
to the whole phase space of the Schrödinger representation.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable (P : SchrödingerPair S A)
open BMSZ.Howe.SmoothTower Symplectic.Two

variable (hd : A.sig.dim = 1) (h : A.sig.kind ≠ .M) {g : A.G} (hg : g ≠ 1)
include hd h hg

theorem line_phase (x : Phase P.dim) :
    P.model.basis.act
      (pair P.model.howe (S.native.defining.data.rep 1) (A.native.defining.data.rep g)) x = -x := by
  apply P.model.basis.injective
  rw [P.model.basis.act_vec,P.model.basis.vec_neg,map_one]
  apply LinearMap.ext
  intro v
  change (A.native.defining.data.rep g).val (P.model.basis.vec x v) = -(P.model.basis.vec x v)
  exact (action_on_line hd g _).trans (by
    rw [line_negative hd P.source h hg]
    exact neg_one_smul ℂ ((P.model.basis.vec x v) : A.V))

theorem line_reflect (x : Phase P.dim) (t : ℝ) :
    (P.ω.atPoint (1,g)).sym (point x t) = point (-x) t := by
  rw [P.model.implements]
  exact congrArg (fun v ↦ point v t) (P.line_phase hd h hg x)

theorem line_not_scalar (hs : S.sig.dim ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ u, P.sourceOperators g u = c • u :=
  reflect_not_scalar (P.ω.atPoint (1,g)) (P.line_reflect hd h hg)
    (Nat.pos_of_ne_zero (fun e ↦ (P.dim_zero_iff.mp e).elim hs (by omega))) c hc

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
