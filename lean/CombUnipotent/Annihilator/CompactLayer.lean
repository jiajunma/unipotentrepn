import CombUnipotent.Annihilator.CompactFactor

/-! # Comparison with the induced operator on an algebraic subquotient
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical
open BMSZ.Analysis.SectionTen.HarishChandra hiding Factor

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {X : HCModule S} {N : Fibre S.PairAlgebra} {U V : Submodule ℂ X.joint.V}
  (f : Factor X.joint N U V)

include f in
theorem compact_respects (k : S.K.G) :
  Respects (U ⊓ V) V (X.action k) := by
  have hV := (X.joint_stable V).mp (fun a x hx ↦ f.stable a ⟨x, hx⟩)
  refine ⟨?_, hV.2 k⟩
  intro w hw
  refine ⟨?_, hV.2 k w hw.2⟩
  let x : V := ⟨w, hw.2⟩
  have hx : f.q x = 0 := (f.kernel x).mpr hw.1
  have h := f.action (FreeAlgebra.ι ℂ (Sum.inr k)) x
  rw [hx, map_zero] at h
  have hu := (f.kernel _).mp h
  change X.joint.d (FreeAlgebra.ι ℂ (Sum.inr k)) w ∈ U at hu
  rwa [X.joint_right] at hu

theorem induced_compact
    (g : BMSZ.Analysis.SectionTen.HarishChandra.Factor (U ⊓ V) V N.V)
    (he : ∀ v : V, g.q v.val = f.q v) :
    g.induced X.action (compact_respects f) = layerCompact f := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := f.surj w
  rw [← he v]
  refine (g.induced_project (r := X.action) (compact_respects f) k v.prop).trans ?_
  rw [he v]
  let r : S.PairAlgebra := FreeAlgebra.ι ℂ (Sum.inr k)
  refine (congrArg g.q (LinearMap.congr_fun (X.joint_right k).symm v.val)).trans ?_
  exact (he ⟨_, f.stable r v⟩).trans (f.action r v)

end BMSZ.Counting.Continuation.AV.Composition
