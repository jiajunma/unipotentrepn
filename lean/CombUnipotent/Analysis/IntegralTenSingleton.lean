import CombUnipotent.Analysis.IntegralTenTiny

/-! # The nonempty partition omitted by the large-dimension hypothesis -/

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


theorem Successor.small (hs : Successor S A x) (hn : S.sig.dim ≤ 1) :
    (S.sig.kind = .C ∨ S.sig.kind = .Cstar) ∧ S.sig.dim = 0 ∧
      x = 1 ∧ A.rows = [] ∧ A.sig.dim = 0 := by
  have hp := hs.pos
  have h := Neutral.size_of_shift S.dimension
  rw [hs.rows,List.sum_cons] at h
  have hh : (S.sig.kind = .C ∨ S.sig.kind = .Cstar) ∧ S.sig.dim = 0 ∧
      x = 1 ∧ A.rows.sum = 0 := by
    cases k : S.sig.kind <;> rw [k] at h <;> simp only [Neutral.size] at h <;> simp <;> omega
  obtain ⟨hk,hd,hx,ha⟩ := hh
  refine ⟨hk,hd,hx,?_,?_⟩
  · cases he : A.rows with
    | nil => rfl
    | cons y ys =>
      have hy := A.positive y (by simp [he])
      rw [he,List.sum_cons] at ha
      omega
  · have e := Neutral.size_of_shift A.dimension
    rw [ha,hs.dual] at e
    rcases hk with h|h <;> rw [h] at e <;> exact e.1

theorem Stage.empty_size (h : S.rows = []) : S.sig.dim ≤ 1 := by
  have he := Neutral.size_of_shift S.dimension
  rw [h,List.sum_nil] at he
  cases e : S.sig.kind <;> rw [e] at he <;> simp only [Neutral.size] at he <;> omega

namespace Theta
variable (T : Theta S X x) (hn : S.sig.dim ≤ 1)
  (hA : Function.Injective A.native.cover.proj)
  (hS : Function.Injective S.native.cover.proj) (L : Line X)

include hn hA hS L

theorem zero_line : ∃ N : Line T.rep, N.character = UnitaryCharacter.trivial S.G := by
  obtain ⟨_,hz,_,_,ha⟩ := T.descent.small hn
  have := Stage.trivial hz hS
  have := Stage.trivial ha hA
  obtain ⟨e⟩ := T.tiny hz L
  refine ⟨⟨e,UnitaryCharacter.trivial S.G,?_⟩,rfl⟩
  intro g u
  rw [Subsingleton.elim g 1,map_one,map_one,one_mul]
  rfl

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
