import CombUnipotent.Annihilator.HighestWeight

/-! # Composition of pair isomorphisms
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.HCModule.Equivalent
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F} {X Y : HCModule S}

theorem trans {Z : HCModule S} (h : X.Equivalent Y) (g : Y.Equivalent Z) :
  X.Equivalent Z := by
  rcases h with ⟨e, he, he'⟩
  rcases g with ⟨f, hf, hf'⟩
  refine ⟨e.trans f, ?_, ?_⟩
  · intro r v
    change f (e (X.M.d r v)) = Z.M.d r (f (e v))
    rw [he r v, hf r (e v)]
  · intro k v
    change f (e (X.action k v)) = Z.action k (f (e v))
    rw [he' k v, hf' k (e v)]

end BMSZ.Counting.Continuation.AV.HCModule.Equivalent
