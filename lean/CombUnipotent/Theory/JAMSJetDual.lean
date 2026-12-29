import CombUnipotent.Theory.JAMSJetCalculus
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Testing a finite curve by every algebraic linear functional -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem jet_dual {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℂ → V} {u : V} (hp : FiniteJet p u)
    (L : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (p t)) (L u) 0 := by
  induction hp with
  | const v =>
    simpa only [map_zero] using! hasDerivAt_const (0 : ℂ) (L v)
  | add hp hq ihp ihq =>
    simpa only [map_add] using! HasDerivAt.fun_add ihp ihq
  | smul ha hp ihp =>
    simpa only [map_add, map_smul, smul_eq_mul] using! HasDerivAt.fun_mul ha ihp

end BMSZ.Theory.Paper.JAMS.Family
