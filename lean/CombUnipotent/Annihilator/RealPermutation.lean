import CombUnipotent.Annihilator.CompositionPermutation
import CombUnipotent.Annihilator.PairFiltration
import CombUnipotent.Annihilator.PairLabels
import CombUnipotent.Annihilator.RealCategory

/-! # Multiplicity uniqueness for the full compact action
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
    {I : Type} {V : HCModule S} {l m : List I}

theorem RealLabels.perm (X : RealLabels S I) {U : Submodule ℂ V.M.V}
    (s : PairSeries V X.obj U l) (t : PairSeries V X.obj U m) : l.Perm m :=
  Composition.perm (A := fun i ↦ (X.obj i).joint)
    (fun i ↦ (X.obj i).joint_simple.mpr (X.simple i))
    (fun i j e ↦ X.distinct i j (((X.obj i).joint_equivalent _).mp e))
    (PairSeries.joint_iff.mp s) (PairSeries.joint_iff.mp t)

/-- The two remaining finiteness clauses suffice for any exhaustive
simple pair presentation. -/
theorem RealLabels.finite_iff (X : RealLabels S I) :
    FiniteReal X ↔ (∀ Y : HCModule S, ∃ l, PairSeries Y X.obj ⊤ l) ∧
      ∀ χ, Set.Finite {i | Generalized χ (X.obj i).M} :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun _ _ _ ↦ X.perm, h.2⟩⟩

end BMSZ.Counting.Continuation.AV
