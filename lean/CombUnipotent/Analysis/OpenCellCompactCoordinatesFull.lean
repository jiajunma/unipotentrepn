import CombUnipotent.Analysis.OpenCellCompactCoordinatesComplex

/-! # Characterizing the defining matrix image and its maximal compact subgroup -/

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
namespace MatrixCoordinates
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {T : S.G →* (D →L[ℝ] D)} (C : MatrixCoordinates S T)
variable {I : Type*} {F : D → D → ℝ} {a : I → D →ₗ[ℝ] D}

omit [FiniteDimensional ℝ D] in
theorem full (h : C.Forms F a) (L : D ≃ₗ[ℝ] D)
    (hl : ∀ i x, L (a i x) = a i (L x)) (hf : ∀ x y, F (L x) (L y) = F x y) :
    ∃ g, ∀ x, T g x = L x := by
  obtain ⟨i,hi⟩ := h.imag
  obtain ⟨j,hj⟩ := h.real
  let r := (C.e.trans L).trans C.e.symm
  have hr (x) : C.e (r x) = L (C.e x) := C.e.apply_symm_apply _
  have him (x) : r (Complex.I • x) = Complex.I • r x := by
    apply C.e.injective
    rw [hr,← hi,hl,← hr,hi]
  obtain ⟨p,hp⟩ := recover r him
  have ht (x) : C.e (p x) = L (C.e x) := by rw [hp,hr]
  have hj' (x) : S.space.J (p x) = p (S.space.J x) := by
    apply C.e.injective
    rw [← hj,ht,← hl,hj,← ht]
  have hf' (x y) : (S.space.B (p x) (S.space.J (p y))).re =
      (S.space.B x (S.space.J y)).re := by rw [← h.form,← h.form,ht,ht,hf]
  let t : S.space.realGroup := ⟨p,preserves p hj' hf'⟩
  obtain ⟨g,hg⟩ := S.onto t
  refine ⟨g,fun x ↦ ?_⟩
  obtain ⟨v,rfl⟩ := C.e.surjective x
  rw [C.action,hg]
  exact ht v

def Metric (B : D → D → ℝ) : Prop :=
  ∀ x y, B (C.e x) (C.e y) = (S.space.h x y).re

omit [FiniteDimensional ℝ D] in
theorem compact {B : D → D → ℝ} (h : C.Metric B) (g : S.G) :
    g ∈ S.native.K ↔ ∀ x y, B (T g x) (T g y) = B x y := by
  let r : S.space.realGroup := S.native.defining.data.rep g
  have hT (x : S.V) : T g (C.e x) = C.e (r.val x) := C.action g x
  change r.val ∈ S.space.compactGroup ↔ _
  rw [S.space.mem_compactGroup]
  constructor
  · rintro ⟨_,hr⟩ x y
    obtain ⟨x,rfl⟩ := C.e.surjective x
    obtain ⟨y,rfl⟩ := C.e.surjective y
    rw [hT,hT,h,h]
    exact congrArg Complex.re (hr x y)
  · intro he
    have hr (x y : S.V) : (S.space.h (r.val x) (r.val y)).re = (S.space.h x y).re := by
      rw [← h,← h,← hT,← hT,he]
    refine ⟨r.prop,fun x y ↦ Complex.ext (hr x y) ?_⟩
    have hx := hr (Complex.I • x) y
    simp only [ClassicalSpace.h,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Complex.I_mul_re,neg_inj] at hx
    exact hx

end MatrixCoordinates

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
