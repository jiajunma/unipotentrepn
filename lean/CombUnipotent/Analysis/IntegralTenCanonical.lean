import CombUnipotent.Analysis.IntegralTenPainted

/-! # Independence of seminorm bounds in the two uses of a Haar integral -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

theorem same_action {W : Type} [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] {N M : Submodule ℂ W}
    (he : N = M) {π : S.G → W → W} {r : S.G →* ((W ⧸ N) →L[ℂ] (W ⧸ N))}
    {t : S.G →* ((W ⧸ M) →L[ℂ] (W ⧸ M))}
    (hr : ∀ g u, r g (N.mkQ u) = N.mkQ (π g u))
    (ht : ∀ g u, t g (M.mkQ u) = M.mkQ (π g u)) {v : MarkedCycle} :
    S.cycles.has r v → S.cycles.has t v := by
  subst M
  have h : r = t := by
    ext g z
    obtain ⟨u,rfl⟩ := N.mkQ_surjective z
    rw [hr,ht]
  rw [h]
  exact id

variable {T : Theta S X x} {b : Witness X} (I J : T.Integral b)

theorem Integral.form_eq : I.matrix.form = J.matrix.form :=
  J.matrix.unique _ I.matrix.continuous_form I.matrix.formula

theorem Integral.transfer {v : MarkedCycle} :
    S.cycles.has ((Symplectic.target T.Ω).onQuotient I.matrix) v →
    S.cycles.has ((Symplectic.target T.Ω).onQuotient J.matrix) v :=
  same_action (congrArg LinearMap.ker (I.form_eq J))
    (π := fun g ↦ (Symplectic.target T.Ω).onTensor X.E g)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem Integral.read {f : Signs × Bool → Three} {P : Program S A}
    (h : Reads T I P f) : Reads T J P f :=
  {h with integral := I.transfer J h.integral}

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
