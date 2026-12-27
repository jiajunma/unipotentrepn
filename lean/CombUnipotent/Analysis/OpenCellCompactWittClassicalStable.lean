import CombUnipotent.Analysis.OpenCellCompactWittClassicalPlane

/-! # The auxiliary operators and their adjoints on a null flag -/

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
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

omit [FiniteDimensional ℝ Z] in
theorem inter (i x) : C'.ops p.metric₂ i (p.j x) = p.j (C.ops p.metric₁ i x) := by
  rcases i with ⟨i,_|_⟩
  · exact p.middle_op i x
  · change (C'.axis p.metric₂ i).symm _ = p.j ((C.axis p.metric₁ i).symm x)
    have hi (u) : C'.axis p.metric₂ i (p.j u) = p.j (C.axis p.metric₁ i u) :=
      p.middle_op i u
    apply (C'.axis p.metric₂ i).injective
    rw [LinearIsometryEquiv.apply_symm_apply,hi,LinearIsometryEquiv.apply_symm_apply]

open ContinuousLinearMap
def c (i : Bool × Bool) : Z →ₗ[ℝ] Z :=
  (adjoint p.l.toContinuousLinearMap).toLinearMap.comp
    ((C'.ops p.metric₂ i).comp p.l.toLinearMap)

omit [FiniteDimensional ℝ D] in
theorem forward (i z) :
    C'.axis p.metric₂ i (p.l z) = p.l (p.c (i,false) z) := by
  change C'.basic i (p.l z) = p.l ((adjoint p.l.toContinuousLinearMap) (C'.basic i (p.l z)))
  obtain ⟨w,hw⟩ := p.flag_op i z
  rw [hw,Gram.left_inverse]

omit [FiniteDimensional ℝ D] in
theorem stable (i z) : C'.ops p.metric₂ i (p.l z) = p.l (p.c i z) := by
  rcases i with ⟨i,_|_⟩
  · exact p.forward i z
  · have hi : Function.Injective (p.c (i,false)) := by
      intro a b h
      apply p.l.injective
      apply (C'.axis p.metric₂ i).injective
      rw [p.forward,p.forward,h]
    obtain ⟨w,rfl⟩ := LinearMap.injective_iff_surjective.mp hi z
    change (C'.axis p.metric₂ i).symm (p.l (p.c (i,false) w)) =
      p.l ((adjoint p.l.toContinuousLinearMap)
        ((C'.axis p.metric₂ i).symm (p.l (p.c (i,false) w))))
    rw [← p.forward,LinearIsometryEquiv.symm_apply_apply,Gram.left_inverse]

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
