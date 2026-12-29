import CombUnipotent.Howe.FiniteReading
import CombUnipotent.AC.ExactProjection
import CombUnipotent.Analysis.IntegralCycleReflectionRecover

/-!
# Reading a kernel in the two categories

Use the ideal of the rank conditions, so no nonempty-shape hypothesis
is needed. Exactness and the two endpoint readings determine the
full class of every filtration of the specified kernel.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized Cayley.KS
open Cycle Cycle.Stabilizer BMSZ.Howe.SmoothTower
open scoped Classical Fibres

variable {S : ClassicalGroup} {xs : DualPart} {w : MarkedCycle} {d : S.CoverData}
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup X] [Module ℂ X]
  {π : S.G →* (E →L[ℂ] E)} {M : HC (rowCover S) X} {j : X →ₗ[ℂ] E}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {N : HC (rowCover S) Y}
  {u v : MarkedCycle} (q : HC.Projection M N)

theorem paired_at_row (hw : (FamilyBounds.lines d xs).has π w) :
    (rowClass S xs w,w) ∈
      paired (rowCover S) (orbitRanks S.space xs) S.sig.kind (SquareRoot.root S.space S.sig.kind) := by
  obtain ⟨_,_,_,_,ht⟩ := marked_at_row hw
  have he := paired_decode (rowIndex S xs) (FamilyBounds.kind S) (row_correction S) ht
  unfold rowClass
  rw [show decode (rowIndex S xs) (FamilyBounds.kind S) (row_correction S) w = _ from he]
  exact ht

include q

theorem HC.Projection.kernel_cycle {F : HC.Filtration M} {U : HC.Filtration N}
    (hf : F.Marks xs u) (hu : U.Marks xs v) (K : HC.Filtration (HC.sub q.respects.ker)) :
    let C := Mixed.classes (rowCover S) xs
    C.valid K.good.graded ∧ C.value K.good.graded = rowClass S xs (u-v) ∧
      (C.value K.good.graded = 0 ↔ u = v) := by
  have hp := ((Mixed.domain _ _ _).mp hf.1).2.1
  obtain ⟨_,_,hk,_,_,he⟩ := HC.rank_cycles q.seq F.good F.agrees K.good K.agrees U.good U.agrees hp
  refine ⟨hk,?_,?_⟩
  · rw [map_sub,← hf.value,← hu.value,he,add_sub_cancel_right]
  have hh := paired_iff (rowIndex S xs) (FamilyBounds.kind S) (row_correction S) hf.2 hu.2
  let C := Mixed.classes (rowCover S) xs
  have eq : C.value K.good.graded = 0 ↔ C.value F.good.graded = C.value U.good.graded := by
    constructor
    · intro h
      exact he.trans (by rw [h,zero_add])
    intro h
    exact add_right_cancel (he.symm.trans (h.trans (zero_add _).symm))
  exact eq.trans hh

theorem HC.Projection.marked_kernel {F : HC.Filtration M} {U : HC.Filtration N}
    (hf : F.Marks xs u) (hu : U.Marks xs v)
    (hw : (FamilyBounds.lines d xs).has π w) (he : u = w + v)
    (K : HC.Filtration (HC.sub q.respects.ker)) : K.Marks xs w := by
  obtain ⟨hk,hk',_⟩ := q.kernel_cycle hf hu K
  refine ⟨hk,?_⟩
  rw [hk',he,add_sub_cancel_right]
  exact paired_at_row hw

end BMSZ.AC
