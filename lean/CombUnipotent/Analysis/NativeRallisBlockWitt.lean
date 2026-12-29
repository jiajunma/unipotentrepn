import CombUnipotent.Analysis.NativeRallisBlockStabilizer

/-! # The actual small parabolic from the middle summand and the flag -/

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

def W : WittParabolic.Coordinates B₀ D Z (Bool × Bool) where
  j := p.j
  l := p.l
  a := C.ops p.metric₁
  b := C'.ops p.metric₂
  c := p.c
  M := C'.space p.metric₂
  size := p.size
  isometry := C'.rotate_metric p.metric₂
  middle x := ⟨C.rotate x,p.middle x⟩
  orth := p.orth
  null := p.null
  middle_op := p.inter
  flag_op := p.stable
  preserve := C'.preserve p.metric₂
  commute := C'.commute p.metric₂
  full := C'.full (C'.forms p.metric₂)
  cover := C'.small F.phase.target

theorem middleAction : p.W.Middle A₀ m₀ := by
  refine ⟨p.action,p.split,fun L hl hf ↦ C.full (C.forms p.metric₁) L hl (fun x y ↦ ?_)⟩
  rw [← p.pair,← p.pair]
  exact hf x y

theorem compactImage : p.W.CompactImage U.native.K.subtype := by
  intro g
  rw [← C'.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) p.metric₂ g]
  exact ⟨by rintro ⟨k,rfl⟩; exact k.prop,fun hg ↦ ⟨⟨g,hg⟩,rfl⟩⟩

attribute [local instance] locally
open WittParabolic.Coordinates

include p in
theorem covering :
    Function.Injective B₀ ∨ (IsClosedMap B₀ ∧ IsPreconnected (Set.range A₀)) := by
  by_cases h : U.sig.kind = .M
  · have ht : A.sig.kind = .M := F.d.src.trans (F.d.tgt.symm.trans h)
    obtain ⟨hε,hd⟩ := Diagram.symplectic (Or.inr ht)
    exact Or.inr ⟨(p.W.proper C'.cont).isClosedMap,
      OpenCell.Compact.Symplectic.matrix_preconnected hd C.e A₀ hε
        A.native.defining.data.rep A.onto C.action⟩
  · exact Or.inl (C'.faithful F.phase.target h)

def par : Gram.Parabolic m₀ p.W.small.subtype U.native.K.subtype :=
  parabolic p.middleAction p.covering p.compactImage p.W.subtype

def Y : Gram.Witt p.par A₀ B₀ Z :=
  witt p.middleAction p.covering p.compactImage p.W.subtype

theorem radical : Diagonal.Forms.FaithfulRadical p.par B₀ :=
  faithful p.middleAction p.covering p.compactImage p.W.subtype

theorem closed : IsClosed (p.W.small : Set U.G) := p.W.closed_small C'.cont

theorem hflag (h) (hh : ∀ z, ∃ w, B₀ h (p.Y.l z) = p.Y.l w) : h ∈ p.par.P :=
  (show p.W.Stable h from hh)

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
