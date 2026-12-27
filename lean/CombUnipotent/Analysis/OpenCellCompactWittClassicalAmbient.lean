import CombUnipotent.Analysis.OpenCellCompactWittClassicalWitt

/-! # Ambient action in the defining orthogonal decomposition -/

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

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include p in
theorem ambient (x y) :
    C'.realForm (C₀.e x).2 (C₀.e y).2 - C.realForm (C₀.e x).1 (C₀.e y).1 =
      (R.space.B x (R.space.J y)).re := by
  rw [p.decomposition,p.decomposition,C'.realForm_apply p.metric₂,C.realForm_apply p.metric₁,
    (F.d k).space.form,(F.d k).space.real]
  simp [ClassicalSpace.opposite]
  ring

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include p in
theorem preserved (t x y) :
    C'.realForm (T t x).2 (T t y).2 - C.realForm (T t x).1 (T t y).1 =
      C'.realForm x.2 y.2 - C.realForm x.1 y.1 := by
  obtain ⟨x,rfl⟩ := C₀.e.surjective x
  obtain ⟨y,rfl⟩ := C₀.e.surjective y
  erw [C₀.action,C₀.action,p.ambient,p.ambient,MatrixCoordinates.form_action]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include p in
theorem generators (i x) :
    (C.basic i (C₀.e x).1,C'.basic i (C₀.e x).2) = C₀.e (MatrixCoordinates.generator R i x) := by
  rw [p.decomposition,p.decomposition,C.basic_apply,C'.basic_apply]
  cases i
  · change _ = (C.e ((F.d k).space.e (Complex.I • x)).1,
      C'.e ((F.d k).space.e (Complex.I • x)).2)
    rw [map_smul]
    rfl
  · change _ = (C.e ((F.d k).space.e (R.space.J x)).1,C'.e ((F.d k).space.e (R.space.J x)).2)
    rw [(F.d k).space.real]
    rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include p in
theorem ambient_basic (i t x) : T t (C.basic i x.1,C'.basic i x.2) =
    (C.basic i (T t x).1,C'.basic i (T t x).2) := by
  obtain ⟨x,rfl⟩ := C₀.e.surjective x
  erw [p.generators,C₀.action,C₀.action,p.generators,MatrixCoordinates.generator_action]

omit [FiniteDimensional ℝ Z] in
theorem ambient_ops (i t x) : T t (C.ops p.metric₁ i x.1,C'.ops p.metric₂ i x.2) =
    (C.ops p.metric₁ i (T t x).1,C'.ops p.metric₂ i (T t x).2) := by
  rcases i with ⟨i,_|_⟩
  · exact p.ambient_basic i t x
  · let a := C.axis p.metric₁ i
    let b := C'.axis p.metric₂ i
    let w := (a.symm x.1,b.symm x.2)
    have he : T t (a w.1,b w.2) = (a (T t w).1,b (T t w).2) := p.ambient_basic i t w
    have ht : (a w.1,b w.2) = x := Prod.ext (a.apply_symm_apply _) (b.apply_symm_apply _)
    rw [ht] at he
    change T t w = (a.symm (T t x).1,b.symm (T t x).2)
    rw [he]
    simp

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
