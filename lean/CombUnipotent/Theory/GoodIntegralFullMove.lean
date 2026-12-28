import CombUnipotent.Theory.GoodIntegralFullFamily
import CombUnipotent.Theory.GoodIntegralInducedWeak

/-! # Pass the computed support to a new section realization -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace GoodIntegral.FullBound
open WavefrontRow

open ClassicalGroup
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {U : InductionStep.ClassicalGroup} {Y Y' : Sections U} {a : U.CoverData} {ys : DualPart}

theorem Controlled.move (h : Controlled a ys Y.τ)
    (hs : ∀ y, Continuous fun g ↦ Y.τ g y)
    (e : Y.X →L[ℂ] Y'.X) (he : Function.Surjective e)
    (hv : ∀ g b, e (Y.τ g b) = Y'.τ g (e b)) :
    Controlled a ys Y'.τ := by
  have hY := Weak.compact_admits (A := U) hs
  have : SeparatingDual ℂ Y.X := Moment.separating
  have : SeparatingDual ℂ Y'.X := Moment.separating
  obtain ⟨M,f,hM⟩ := h
  obtain ⟨N,g,t,ht⟩ := f.image hY.strong hY.average e he hv
  exact ⟨N,g,fun T hN ↦ hM T (Module.support_subset_of_surjective t ht hN)⟩

variable {A R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)

/-- An independent option for flags on which there is a matrix computation. -/
theorem of_matrix (h : Setup s xs q) (hs : MatrixSupport Z u Y.τ) :
    Controlled (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) Y.τ := by
  obtain ⟨N,g,hN⟩ := hs
  have he : U.space.ε = if Orbit.orthogonal s.dual then 1 else -1 := by
    rw [(kind U).2,(Z.family.d k).tgt,Z.family.kind]
  refine ⟨N,g,fun T hT ↦ ?_⟩
  have hb := matrix_upper _ he (ranges u h).1 (h.good.descent h.part).parity
    (Weak.dimensions u h) (hN hT)
  rw [u.split.rank] at hb
  exact hb

end GoodIntegral.FullBound
end BMSZ.Theory
