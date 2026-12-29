import CombUnipotent.Annihilator.LayerPair
import CombUnipotent.Annihilator.TestSeries

/-! # Composition series for finite-dimensional real pairs
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.RealLabels
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {I : Type} (Y : RealLabels S I)

open Composition

theorem finite_layer {X : HCModule S} {N : Fibre S.PairAlgebra}
    {U V : Submodule ℂ X.joint.V} (s : N.Simple) (f : Factor X.joint N U V)
    [FiniteDimensional ℂ N.V] :
    ∃ i, Equivalent N (Y.obj i).joint := by
  obtain ⟨i, he⟩ := Y.exhaustive (finitePair f) (finitePair_simple f s)
  obtain ⟨e, h⟩ := ((finitePair f).joint_equivalent (Y.obj i)).mpr he
  refine ⟨i, e, ?_⟩
  intro a v
  rw [← finitePair_joint f]
  exact h a v

/-- Includes the zero object and arbitrary component groups. No
finiteness assumption on the set of labels is required. -/
theorem finite_series (X : HCModule S) [FiniteDimensional ℂ X.M.V] :
    ∃ l, PairSeries X Y.obj ⊤ l := by
  haveI : FiniteDimensional ℂ X.joint.V := inferInstanceAs (FiniteDimensional ℂ X.M.V)
  suffices ∃ l, Series X.joint (fun i ↦ (Y.obj i).joint) ⊤ l by
    obtain ⟨l, hl⟩ := this
    exact ⟨l, PairSeries.joint_iff.mpr hl⟩
  apply series_of_test X.joint _ ⊤ inferInstance
  · intro U T ht _ _
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (show ¬ (T : Set X.joint.V) ⊆ U from ht.not_ge)
    exact ⟨x, Submodule.mem_top, hx, hn⟩
  · intro N U T hs f
    letI : FiniteDimensional ℂ N.V := Module.Finite.of_surjective f.q f.surj
    exact Y.finite_layer (X := X) hs f

end BMSZ.Counting.Continuation.AV.RealLabels
