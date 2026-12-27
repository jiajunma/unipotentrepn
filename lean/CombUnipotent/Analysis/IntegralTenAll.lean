import CombUnipotent.Analysis.IntegralTenIsomorphism

/-! # The integral comparison at every nonempty stage -/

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

theorem Series.full_integral {xs : DualPart} {p : Paint (x :: xs)}
    {s : p.Realizes S} {a : p.tail.Realizes A} (T : Theta S X x) (d : T.RowData s a)
    (previous : Series p.tail X) (b : Witness X) :
    Nonempty (T.Integral b) ∧ ∀ I : T.Integral b, T.Identifies I := by
  obtain ⟨_,hp,r⟩ := previous.verified.1.induction
  refine ⟨T.integral_exists b hp,fun I ↦ ?_⟩
  by_cases h : S.sig.dim ≤ 1
  · obtain ⟨ha,hs,_⟩ := d.small h
    obtain ⟨hk,_,_,_,hd⟩ := T.descent.small h
    have hnm : A.sig.kind ≠ .M := by
      rw [T.descent.dual]
      rcases hk with h|h <;> simp [h,Kind.dual]
    have := Stage.trivial hd (ha hnm)
    obtain ⟨L,_⟩ := previous.verified.2 (by omega)
    obtain ⟨N,_⟩ := T.singleton h ha hs L
    exact T.identifies_of_nonzero I N.irreducible (T.positive_bound b hp I).1.projects
      (T.nonzero_of_trivial I r.nonzero)
  · exact Series.identifies (by omega) T d previous b I

end InductionStep

end BMSZ.Analysis.SectionTen
