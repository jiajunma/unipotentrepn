import CombUnipotent.Analysis.OpenCellCompactMetaplecticLift
import CombUnipotent.Analysis.OpenCellCompactMetaplecticContinuous

/-! # The canonical middle embedding with the same compact phase, including rank zero -/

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
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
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

namespace NativeMiddle
variable {C C'} (p : NativeMiddle C C')

open ClassicalSpace OrthogonalSum

variable (a : A.CoverData) (d : U.CoverData) (same : A.sig.kind = .M ↔ U.sig.kind = .M)

include a d same in
theorem covering :
    ∃ m : A.G →* U.G, Continuous m ∧
      (∀ g, p.Acts g (m g)) ∧ (A.sig.kind = .M →
        ∀ t : A.native.K, d.standard.line.value (m t) = a.standard.line.value t) := by
  by_cases ha : A.sig.kind = .M
  · have hK (t : A.native.K) : p.projection t ∈ U.matrix.compact := by
      obtain ⟨u,h⟩ := U.native.cover.onto (p.projection t)
      have he := p.compact_middle ((p.projection_iff _ _).mp h) t.prop
      rw [← h]
      exact he
    obtain ⟨m,hm,hp,hq⟩ := lift a d ha (same.mp ha) p.projection p.continuous_projection hK
      (fun t u h ↦ p.grade_det ((p.projection_iff _ _).mp h))
    exact ⟨m,hm,fun g ↦ (p.projection_iff _ _).mp (hp g),fun _ ↦ hq⟩
  have hi := d.linear (same.not.mp ha)
  let e := MulEquiv.ofBijective U.native.cover.proj ⟨hi,U.native.cover.onto⟩
  have hc : Continuous e.symm := by
    have hh := U.native.cover.proper.isClosedMap.isQuotientMap
      U.native.cover.cont U.native.cover.onto
    exact hh.continuous_iff.mpr (continuous_id.congr (fun g ↦ (e.symm_apply_apply g).symm))
  exact ⟨e.symm.toMonoidHom.comp p.projection,hc.comp p.continuous_projection,
    fun g ↦ (p.projection_iff _ _).mp (e.apply_symm_apply _),fun h ↦ (ha h).elim⟩

include a d same in
theorem faithful :
    ∃ m : A.G →* U.G, Continuous m ∧ Function.Injective m ∧
      (∀ g, p.Acts g (m g)) ∧ (A.sig.kind = .M →
        ∀ t : A.native.K, d.standard.line.value (m t) = a.standard.line.value t) := by
  obtain ⟨m,hm,h₁,h₂⟩ := p.covering a d same
  refine ⟨m,hm,?_,h₁,h₂⟩
  refine (injective_iff_map_eq_one _).mpr ?_
  intro g hg
  have h := (C.kernel _).mp (p.middle_kernel m h₁ hg)
  by_cases ha : A.sig.kind = .M
  · have he : d.standard.line.value (m g) = a.standard.line.value g := h₂ ha ⟨g,ker_compact h⟩
    apply a.standard.line.genuine ha _ h
    rw [hg,d.standard.line.one] at he
    exact he.symm
  exact a.standard.faithful ha (h.trans (map_one _).symm)

end NativeMiddle
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
