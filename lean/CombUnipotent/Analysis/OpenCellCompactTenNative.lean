import CombUnipotent.Analysis.OpenCellCompactTenType

/-! # The source type and injectivity of the block embeddings in Section 10 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind} {xs : DualPart} {q : Signs}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  (D₀ : Diagonal Y P T F.j F.ι)

include F k C C₀ in
theorem diagonal_type (hs : s = .Cstar ∨ s = .Dstar → E.s = -1) :
    W.DiagonalType.{0} M hj E s := by
  have hl : s ≠ .B → Function.Injective T := fun h ↦
    (F.d k).linear C₀ (F.phase k) (by rwa [F.kind])
  have he : A.sig.kind = s.dual := by rw [(F.d k).src,F.kind]
  cases h : s
  case B | D =>
    obtain ⟨hε,hd⟩ := Diagram.symplectic (A := A) (by rw [he,h]; simp [Kind.dual])
    exact ⟨A.V,_,_,A.space,C.e,A.native.defining.data.rep,hε,hd,A.onto,C.action⟩
  case C | M => trivial
  case Cstar | Dstar =>
    exact ⟨hs (by simp [h]),hl (by simp [h])⟩

include k D₀ C C' in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem embeddings (hm : A.sig.kind = .M → Function.Injective m₀) :
    Function.Injective F.j ∧ Function.Injective F.ι ∧ Function.Injective m₀ := by
  have h : Function.Injective m₀ := by
    by_cases hA : A.sig.kind = .M
    · exact hm hA
    · intro g g' he
      apply C.faithful (F.phase k).source hA
      ext x
      apply Y.j.injective
      rw [← Y.middle,← Y.middle,he]
  refine ⟨?_,?_,h⟩
  · by_cases hA : A.sig.kind = .M
    · rw [← F.left k]
      exact ((F.d k).genuine hA).1
    · intro g g' he
      apply C.faithful (F.phase k).source hA
      ext x
      exact congrArg Prod.fst ((D₀.left g x 0).symm.trans
        ((congrArg (fun t ↦ T t (x,0)) he).trans (D₀.left g' x 0)))
  · by_cases hU : U.sig.kind = .M
    · rw [← F.right k]
      exact ((F.d k).genuine (by rw [(F.d k).src,← (F.d k).tgt,hU])).2
    · intro g g' he
      apply C'.faithful (F.phase k).target hU
      ext x
      exact congrArg Prod.snd ((D₀.right g 0 x).symm.trans
        ((congrArg (fun t ↦ T t (0,x)) he).trans (D₀.right g' 0 x)))

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
