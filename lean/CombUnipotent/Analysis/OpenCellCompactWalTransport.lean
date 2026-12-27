import CombUnipotent.Analysis.OpenCellCompactWalEmbedding

/-! # Compact transport of the induction plane to the positive coordinates -/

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

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open BMSZ.Analysis.Polar.Lie
open OpenCell.Compact.Wallach

variable (e : p.X ≃ₗ[ℂ] X₀ R) (he : ∀ x, e (p.J x) = J₀ R (e x))

theorem aux_left (i : Bool) (v) :
    p.forms.aux (i,false) (p.forms.aux (i,true) v) = v := by
  apply WithLp.ofLp_injective
  exact Prod.ext ((C.axis p.metric₁ i).apply_symm_apply v.ofLp.1)
    ((C'.axis p.metric₂ i).apply_symm_apply v.ofLp.2)

theorem aux_right (i : Bool) (v) :
    p.forms.aux (i,true) (p.forms.aux (i,false) v) = v := by
  apply WithLp.ofLp_injective
  exact Prod.ext ((C.axis p.metric₁ i).symm_apply_apply v.ofLp.1)
    ((C'.axis p.metric₂ i).symm_apply_apply v.ofLp.2)

include he in
theorem into_ops (i x) :
    p.into e (p.forms.planeOps i x) = p.forms.aux i (p.into e x) := by
  rcases i with ⟨i,_|_⟩
  · exact p.into_generator e he i x
  · have hx : p.forms.planeOps (i,false) (p.forms.planeOps (i,true) x) = x :=
      Subtype.ext (p.aux_left i x.val)
    nth_rw 2 [← hx]
    rw [p.into_generator e he,p.aux_right]

def rep (R : ClassicalGroup) : R.G →* Module.End ℂ R.V :=
  (op R.matrix).comp R.native.cover.proj

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
theorem act (g : R.G) (x : R.V) :
    hilbertMatrix T g (enc C₀ x) = enc C₀ (rep R g x) :=
  congrArg (WithLp.toLp 2) (C₀.action g x)

theorem standard (h : maximal R) : ∃ u : R.native.K, ∀ x : p.X,
    rep R u x.val ∈ X₀ R := by
  obtain ⟨e,he⟩ := p.equivalent h
  have hr := p.splitCoordinates.isometry p.space p.form
  have hj := p.splitCoordinates.middle p.space p.form
  obtain ⟨k,hk,hi,hk'⟩ := CompactFlags.take_arbitrary p.hyper
    (p.forms.ambient_isometry p.space hr hj) (hilbertPlane p.Y).range.subtypeₗᵢ
    (fun x y ↦ p.forms.plane_null p.space hj p.form _ x.prop _ y.prop)
    p.forms.planeOps_apply (p.into_ops e he) (p.into_injective e) (p.into_null e)
  obtain ⟨u,hu⟩ := p.forms.compact_full p.space hj p.form
    p.splitCoordinates.image.compactFull k hi hk'
  refine ⟨u,fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := hk (p.E x)
  have h₁ := (hu (enc C₀ x)).trans hy
  rw [act] at h₁
  have hh : rep R u x.val = (e (p.E.symm y)).val := (enc C₀).injective h₁
  rw [hh]
  exact (e (p.E.symm y)).prop

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
