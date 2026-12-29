import CombUnipotent.Howe.FiniteKernel
import CombUnipotent.Analysis.IntegralCycleReflectionPredecessor

/-!
# Comparing the marked classes of a quotient

At a multiplicity-free source, positivity of the actual kernel class
implies the order on marked cycles. For equality the kernel carries the
zero marking in every good filtration.
-/

noncomputable section
namespace BMSZ.AC.HC.Projection
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized Cayley.KS
open Cycle Cycle.Stabilizer BMSZ.Howe.SmoothTower
open scoped Classical Fibres

variable {S : ClassicalGroup} {xs : DualPart} {u v : MarkedCycle}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {M : HC (rowCover S) X} {N : HC (rowCover S) Y} (q : Projection M N)
  {F : Filtration M} {U : Filtration N}

include q

theorem marks_le (hl : M.FiniteLength) (h : MultiplicityFree u)
    (hf : F.Marks xs u) (hu : U.Marks xs v) : v ≤ u := by
  obtain ⟨K⟩ := filtration_nonempty (q.length hl).1
  obtain ⟨hk,he,_⟩ := q.kernel_cycle hf hu K
  have hp := (Mixed.classes (rowCover S) xs).positive hk
  rw [he,map_sub,← hf.value,← hu.value] at hp
  refine paired_small_le (rowIndex S xs) (FamilyBounds.kind S) (row_correction S)
    hu.2 hf.2 (sub_nonneg.mp hp) ?_
  intro i
  rw [← weak_self,paired_weak (rowIndex S xs) hf.2]
  exact h.weak_le_one i

theorem zero_marks (hf : F.Marks xs u) (hu : U.Marks xs u)
    (K : Filtration (sub q.respects.ker)) :
    K.Marks xs 0 ∧ (Mixed.classes (rowCover S) xs).value K.good.graded = 0 := by
  obtain ⟨hk,_,h⟩ := q.kernel_cycle hf hu K
  have hz := h.mpr rfl
  refine ⟨⟨hk,?_⟩,hz⟩
  rw [hz]
  exact (paired _ _ _ _).zero_mem

end BMSZ.AC.HC.Projection
