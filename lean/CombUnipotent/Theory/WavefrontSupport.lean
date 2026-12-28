import CombUnipotent.Theory.WavefrontMatrix

/-! # A matrix bound on the normalized induction in Proposition 9.5 -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- The associated-variety inclusion for one normalized induction.
It uses only the two Levi shapes from (9.33), the chosen flag and a
good filtration for the section action. -/
def MatrixSupport (ρ : U.G →* (Y →L[ℂ] Y)) : Prop :=
  ∃ N : Layers U.V Y,
    Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ N ∧
    Weak.matrices (A := U) N ⊆ Counting.inducedVariety U.space U.sig.kind u.split.flag
      (DualPart.momentDescent xs (q.1+q.2)) [finrank ℂ u.split.flag]

variable {ρ : U.G →* (Y →L[ℂ] Y)} {N : Layers U.V Y}

/-- Pass from the classical complex inclusion to the exact graded
support bound needed at the doubled orbit, on any good filtration. -/
theorem bounded_of_matrix [SeparatingDual ℂ Y]
    (h : Setup s xs q) (hs : MatrixSupport Z u ρ)
    (g : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ N) :
    bounded (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) N.Gr := by
  obtain ⟨N',g',hi⟩ := hs
  have he : U.space.ε = if Orbit.orthogonal s.dual then 1 else -1 := by
    rw [(kind U).2,(Z.family.d k).tgt,Z.family.kind]
  apply Weak.rank_support (d := (Z.phase i).target) g
  intro T hT
  have hh : T ∈ Weak.matrices (A := U) N' := Weak.support_le g g' hT
  have hb := matrix_upper _ he (ranges u h).1 (h.good.descent h.part).parity
    (Weak.dimensions u h) (hi hh)
  rw [u.split.rank] at hb
  exact hb

end WavefrontRow
end BMSZ.Theory
