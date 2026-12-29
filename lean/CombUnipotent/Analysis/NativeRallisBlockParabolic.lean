import CombUnipotent.Analysis.NativeRallisBlockWitt

/-! # The large Siegel stabilizer and the orthogonal sum in these coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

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
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace BlockPlane
variable {C C' C₀} (p : BlockPlane C C' C₀ F m₀ Z)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include p in
theorem ambient (x y) :
    C'.realForm (C₀.e x).2 (C₀.e y).2 - C.realForm (C₀.e x).1 (C₀.e y).1 =
      (R.space.B x (R.space.J y)).re := by
  rw [p.decomposition,p.decomposition,C'.realForm_apply p.metric₂,C.realForm_apply p.metric₁,
    F.d.space.form,F.d.space.real]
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
  · change _ = (C.e (F.d.space.e (Complex.I • x)).1,
      C'.e (F.d.space.e (Complex.I • x)).2)
    rw [map_smul]
    rfl
  · change _ = (C.e (F.d.space.e (R.space.J x)).1,C'.e (F.d.space.e (R.space.J x)).2)
    rw [F.d.space.real]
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

def forms : Diagonal.Forms p.Y T (Bool × Bool) where
  u := C.realForm
  d := C'.realForm
  nondeg x h := by
    obtain ⟨y,hy⟩ := (C.operator p.metric₁).surjective x
    change C.rotate y = x at hy
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact (show ⟪x,x⟫_ℝ = 0 by simpa only [MatrixCoordinates.realForm,hy] using h y)
  zero y := inner_zero_right _
  split x y z w := (p.W.pair_plane x y z w).trans (p.pair x y)
  preserve := p.preserved
  a := C.ops p.metric₁
  b := C'.ops p.metric₂
  c := p.c
  commute := p.ambient_ops
  middle := p.inter
  iso := p.stable

def space : Hyperbolic.Space p.forms.b := C'.space p.metric₂

theorem form (x y) : p.forms.d x y = p.space.form x y := rfl

theorem splitCoordinates : F.SplitCoordinates C C' C₀ p.forms :=
  ⟨p.decomposition,C.realForm_apply p.metric₁,C'.realForm_apply p.metric₂,p.metric₁,p.metric₂,
    ⟨(false,false),C.ops_false p.metric₁,C'.ops_false p.metric₂⟩,
    (true,false),C.ops_true p.metric₁,C'.ops_true p.metric₂⟩

theorem central (g) (hg : B₀ g = 1) : g ∈ p.par.R := p.W.kernel_levi g hg

def fixes (t : R.G) := ∀ x z, ∃ y w, T t (plane p.Y x z) = plane p.Y y w

theorem on_plane {t} (h : p.fixes t) (x : D × Z) :
    T t (planeMap p.Y x) = planeMap p.Y (planeEnd p.Y T t x) := by
  obtain ⟨v,w,hw⟩ := h x.1 x.2
  change T t (plane p.Y x.1 x.2) =
    planeMap p.Y (planeProject p.Y (T t (plane p.Y x.1 x.2)))
  rw [hw,plane_left]
  rfl

theorem inverse {t} (h : p.fixes t) : p.fixes t⁻¹ := by
  have hi (u) : T t⁻¹ (T t u) = u := by
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← map_mul,
      inv_mul_cancel,map_one]
    rfl
  have hinj : Function.Injective (planeEnd p.Y T t) := by
    intro x y e
    have he := congrArg (T t⁻¹ ∘ planeMap p.Y) e
    simp only [Function.comp_apply,← p.on_plane h,hi] at he
    have hh := congrArg (planeProject p.Y) he
    change planeProject p.Y (plane p.Y x.1 x.2) = planeProject p.Y (plane p.Y y.1 y.2) at hh
    simpa only [plane_left] using hh
  intro x z
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hinj (x,z)
  refine ⟨w.1,w.2,?_⟩
  change T t⁻¹ (planeMap p.Y (x,z)) = planeMap p.Y w
  rw [← hw,← p.on_plane h,hi]

def large : Subgroup R.G where
  carrier := {t | p.fixes t}
  one_mem' x z := ⟨x,z,by rw [map_one]; rfl⟩
  mul_mem' := by
    intro t r ht hr
    change p.fixes (t*r)
    change p.fixes t at ht
    change p.fixes r at hr
    intro x z
    obtain ⟨y,w,hw⟩ := hr x z
    rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hw]
    exact ht y w
  inv_mem' := fun h ↦ p.inverse h

theorem large_iff (t : R.G) :
    t ∈ p.large ↔ ∀ x z, ∃ y w, T t (plane p.Y x z) = plane p.Y y w := Iff.rfl

theorem diagonal : Diagonal p.Y p.large T F.j F.ι := p.splitCoordinates.diagonal p.large_iff

theorem closed_large : IsClosed (p.large : Set R.G) := p.diagonal.closed C₀.cont

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
