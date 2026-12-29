import CombUnipotent.Analysis.NativeRallisBlockIsotropic

/-! # Intrinsic alignment with the standard positive weight space -/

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

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

open BMSZ.Analysis.Polar.Lie OpenCell.Compact.Wallach
open NativePlane (sign enc rep act X₀)

open BMSZ.Theory

structure Aligned where
  u : R.native.K
  equiv : p.X ≃ₗ[ℂ] X₀ R
  moves : ∀ x : p.X, (equiv x).val = rep R u x.val

/-- Use transitivity on maximal isotropic subspaces of the actual
defining space. No hypothesis on a lift parameter enters the alignment. -/
theorem align : Nonempty p.Aligned := by
  have h := SiegelSeed.matched_row R.native.matched
  have hm := p.nativeFrame.maximal
  have hx : Maximal (Orbit.Isotropic R.space) (X₀ R) := by
    refine (Orbit.Isotropic.maximal_iff h).mpr ⟨⟨fun _ ↦ J_stable _,fun _ hx _ hy ↦
      Wallach.null (NativePlane.H R) hx hy⟩,?_⟩
    rw [← ((Orbit.Isotropic.maximal_iff h).mp hm).2,
      SiegelSeed.maximal_rank R.native.matched hm]
    exact dim_plus (NativePlane.H R)
  obtain ⟨u,he,_⟩ := SiegelSeed.compact_conjugate (R := R) hm hx
  exact ⟨u,(SiegelSeed.rep R u).val.ofSubmodules p.X (X₀ R) he,fun _ ↦ rfl⟩

theorem parabolic (t : R.G) :
    t ∈ p.large ↔ ∀ x ∈ p.X, rep R t x ∈ p.X := by
  rw [Diagonal.Forms.parabolic p.diagonal]
  constructor
  · intro h x hx
    change enc C₀ (rep R t x) ∈ (hilbertPlane p.Y).range
    rw [← act]
    exact h _ hx
  · intro h v hv
    obtain ⟨x,rfl⟩ := (enc C₀).surjective v
    rw [act]
    exact h x hv

theorem block_apply (t : p.large) (x : p.X) :
    (p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal t) x).val = rep R t x.val := by
  apply (enc C₀).injective
  rw [← act]
  let f := restriction p.diagonal t
  change (p.E (p.E.symm (f (p.E x)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

namespace Aligned
variable {p} (r : p.Aligned)

theorem back (x : R.V) (hx : x ∈ X₀ R) : rep R (r.u : R.G)⁻¹ x ∈ p.X := by
  obtain ⟨y,hy⟩ := r.equiv.surjective (⟨x,hx⟩ : X₀ R)
  have he : x = rep R r.u y.val := (congrArg Subtype.val hy).symm.trans (r.moves y)
  rw [he,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  exact y.prop

variable {g : R.G} {b : R.native.model.triangular} (hg : R.native.cover.proj g = b)
include hg in
theorem conjugate : (r.u : R.G)⁻¹ * g * r.u ∈ p.large := by
  rw [p.parabolic]
  intro x hx
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  apply r.back
  have hv : rep R r.u x ∈ X₀ R := by
    rw [← show (r.equiv ⟨x,hx⟩).val = rep R r.u x from r.moves _]
    exact (r.equiv ⟨x,hx⟩).prop
  have he : rep R g = op R.matrix b := congrArg (op R.matrix) hg
  rw [he]
  exact preserve R.matrix (NativePlane.H R) R.native.native b _ hv

include hg in
theorem det_conjugate :
    LinearMap.det (p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal
      ⟨_,r.conjugate hg⟩)) =
      (Real.exp (R.sig.kind.mult * ∑ i, (Native.axis R.matrix (NativePlane.H R) R.native.native).H b i) : ℂ) := by
  let t : p.large := ⟨_,r.conjugate hg⟩
  let L := p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal t)
  have e : r.equiv.conj L =
      (op R.matrix b).restrict (preserve R.matrix (NativePlane.H R) R.native.native b) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := r.equiv.surjective y
    apply Subtype.ext
    change (r.equiv (L (r.equiv.symm (r.equiv x)))).val = op R.matrix b (r.equiv x).val
    rw [LinearEquiv.symm_apply_apply,r.moves,r.moves]
    have he : op R.matrix b = rep R g := congrArg (op R.matrix) hg.symm
    rw [he,show (L x).val = rep R ((r.u:R.G)⁻¹*g*r.u) x.val from p.block_apply _ _,
      ← mul_apply_eq_comp,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      map_mul,mul_apply_eq_comp]
  exact (LinearMap.det_conj L r.equiv).symm.trans
    ((congrArg LinearMap.det e).trans (character R.matrix (NativePlane.H R) R.native.native b))

end Aligned

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
