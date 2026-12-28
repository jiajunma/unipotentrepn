import CombUnipotent.Theory.SiegelLiftPlane

/-! # A lift of a stabilizing reflection squares to the nonidentity deck element -/

noncomputable section

namespace BMSZ.Theory.SiegelLift
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open BMSZ.Theory.SiegelCharacter Analysis.Symplectic
open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive ClassicalSpace
open Analysis.Polar.Conjugacy

open Analysis.Symplectic.Two Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)

theorem stabilizes {x : R.V} (hx : x ∈ p.X) {v : R.V} (hv : v ∈ p.X) :
    reflect R.space x v ∈ p.X := by
  rw [reflect,LinearMap.comp_apply,phaseLine_fix (perpendicular p hv hx),phaseLine_apply]
  exact p.X.add_mem hv (p.X.smul_mem _ hx)

theorem metaplectic (F : Family A U R s xs q) (k : Cases s xs) (hs : s = .B) :
    R.sig.kind = .M := by
  rw [(F.d k).mp,(F.d k).src,F.kind,hs]
  rfl

theorem reflection (hs : s = .B) (hn : 0 < R.sig.dim) :
    ∃ t : p.large, t.val ∈ R.native.K ∧
      R.native.defining.data.rep (t.val * t.val) = 1 ∧ gradeDet R.native.defining t.val = -1 := by
  have hm := metaplectic F k hs
  have hd : R.space.d = -1 := by
    rw [R.native.matched.d,Analysis.Polar.Lie.grading,hm]
  obtain ⟨x,hx,hu,hj⟩ := fixed_unit p (.inl hs) hn
  have hp := perpendicular p hx hx
  obtain ⟨a,ha,hsq,he⟩ := compact_reflection hd hu hj hp
  obtain ⟨t,ht⟩ := R.onto a
  have ht' : t ∈ p.large := by
    rw [p.parabolic]
    intro v hv
    change (R.native.defining.data.rep t).val v ∈ p.X
    rw [ht]
    change a.val v ∈ p.X
    rw [he]
    exact stabilizes p hx hv
  refine ⟨⟨t,ht'⟩,?_,?_,?_⟩
  · change (R.native.defining.data.rep t).val ∈ R.space.compactGroup
    rw [ht]
    exact ha
  · rw [map_mul,ht]
    exact hsq
  · change LinearMap.det (OrthogonalSum.positive R.space (R.native.defining.data.rep t)) = _
    rw [ht]
    exact SiegelLift.grade_minus hd hu hp a ha he

theorem deck (hs : s = .B) (hn : 0 < R.sig.dim) :
    ∃ t : p.large, R.native.defining.data.rep (t*t).val = 1 ∧ t*t ≠ 1 := by
  obtain ⟨t,hk,ht,he⟩ := reflection p hs hn
  let a := (F.phase k).large.standard.line
  have h := (a.square (metaplectic F k hs) t.val hk).trans he
  rw [sq,← a.mul _ hk _ hk] at h
  refine ⟨t,ht,fun e ↦ ?_⟩
  have hy : t.val * t.val = 1 := congrArg Subtype.val e
  rw [hy,a.one] at h
  norm_num at h

end BMSZ.Theory.SiegelLift
