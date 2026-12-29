import CombUnipotent.Annihilator.LayerRecovery
import CombUnipotent.Annihilator.TestSeries

/-! # A finite detection criterion for arbitrary admissible pairs
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.RealLabels
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {I : Type} (Y : RealLabels S I)

open Composition

theorem simple_layer {X : HCModule S} {N : Fibre S.PairAlgebra}
    {U V : Submodule ℂ X.joint.V} (s : N.Simple) (f : Factor X.joint N U V) :
    ∃ i, Equivalent N (Y.obj i).joint := by
  obtain ⟨i, he⟩ := Y.exhaustive (simplePair f s) (simplePair_simple f s)
  obtain ⟨e, h⟩ := ((simplePair f s).joint_equivalent (Y.obj i)).mpr he
  refine ⟨i, e, ?_⟩
  intro a v
  rw [← simplePair_joint f s]
  exact h a v

/-- A test space can depend on the object. Stability uses both the enveloping
algebra and every compact component. -/
theorem series_of_detection (X : HCModule S) (W : Submodule ℂ X.M.V)
    (hf : FiniteDimensional ℂ W)
    (hd : ∀ U T : Submodule ℂ X.M.V, U < T →
      (∀ a, ∀ x ∈ U, X.M.d a x ∈ U) → (∀ k, ∀ x ∈ U, X.action k x ∈ U) →
      (∀ a, ∀ x ∈ T, X.M.d a x ∈ T) → (∀ k, ∀ x ∈ T, X.action k x ∈ T) →
      ∃ x : X.M.V, x ∈ W ∧ x ∈ T ∧ x ∉ U) :
    ∃ l, PairSeries X Y.obj ⊤ l := by
  suffices ∃ l, Series X.joint (fun i ↦ (Y.obj i).joint) ⊤ l by
    obtain ⟨l, hl⟩ := this
    exact ⟨l, PairSeries.joint_iff.mpr hl⟩
  apply series_of_test X.joint _ W hf
  · intro U T lt hu ht
    obtain ⟨hu₁, hu₂⟩ := (X.joint_stable U).mp hu
    obtain ⟨ht₁, ht₂⟩ := (X.joint_stable T).mp ht
    exact hd U T lt hu₁ hu₂ ht₁ ht₂
  · intro N U T hs f
    exact Y.simple_layer (X := X) hs f

end BMSZ.Counting.Continuation.AV.RealLabels
