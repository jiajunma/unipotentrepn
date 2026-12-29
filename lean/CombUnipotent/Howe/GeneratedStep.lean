import CombUnipotent.Howe.SmoothSeries
import CombUnipotent.Theory.GoodIntegralOscillatorCWObjects

/-! # Closed invariant subspaces of the generated ambient actions -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
open BMSZ BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
open BMSZ.Howe.SmoothTower

/-- Transport both chain conditions by the images under a closed equivariant embedding. -/
theorem embedded_chains {G : Type} [Group G] {X Y : Theory.Action G}
    (f : Y.V →L[ℂ] X.V) (e : Y.Intertwines X f) (k : Topology.IsClosedEmbedding f)
    (a : ACC (operators X))
    (d : WellFounded ((· < ·) : Invariant (operators X) → _ → Prop)) :
  ACC (operators Y) ∧ WellFounded ((· < ·) : Invariant (operators Y) → _ → Prop) := by
  classical
  let F : Invariant (operators Y) → Invariant (operators X) := fun N =>
    ⟨N.val.map f.toLinearMap, by
      constructor
      · have heq : ((N.val.map f.toLinearMap : Submodule ℂ X.V) : Set X.V) =
            f '' (N.val : Set Y.V) := by
          ext x
          constructor
          · intro hx
            rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
            exact ⟨y, hy, hyx⟩
          · rintro ⟨y, hy, hyx⟩
            exact Submodule.mem_map.mpr ⟨y, hy, hyx⟩
        rw [heq]
        exact k.isClosedMap (N.val : Set Y.V) N.property.1
      · intro g x hx
        rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
        apply Submodule.mem_map.mpr
        refine ⟨Y.act g y, N.property.2 g y hy, ?_⟩
        rw [← hyx]
        exact e g y⟩
  have hm : StrictMono F := by
    intro S T hST
    have hST' : S.val < T.val := hST
    change S.val.map f.toLinearMap < T.val.map f.toLinearMap
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
      exact Submodule.mem_map.mpr ⟨y, hST'.le hy, hyx⟩
    · intro hEq
      have hback : T.val ≤ S.val := by
        intro x hx
        have hfx : f.toLinearMap x ∈ T.val.map f.toLinearMap :=
          Submodule.mem_map.mpr ⟨x, hx, rfl⟩
        rw [← hEq] at hfx
        rcases Submodule.mem_map.mp hfx with ⟨y, hy, hyx⟩
        have hyx' : y = x := k.injective hyx
        rw [← hyx']
        exact hy
      exact (not_le_of_gt hST') hback
  constructor
  · change WellFounded (fun S T : Invariant (operators Y) => T < S)
    exact (InvImage.wf F a).mono (fun _ _ hlt ↦ hm hlt)
  · exact (InvImage.wf F d).mono (fun _ _ hlt ↦ hm hlt)

/-- The kernel and simple quotient of this step both belong to the generated category. -/
theorem generated_step {R : ClassicalGroup} {Y : Theory.Action R.G}
    (b : Object R Y) (a : ACC (operators Y)) [Nontrivial Y.V] :
  ∃ U Z : Theory.Action R.G, Object R U ∧ Object R Z ∧
        Nonempty (UnitaryLift.ShortExact U Y Z) ∧ Z.Simple := by
  obtain ⟨N, hN⟩ := maximal_exists a
  exact ⟨_, _, Object.sub b N.val N.prop.1 N.prop.2,
    Object.quotient b N.val N.prop.1 N.prop.2,
    ⟨exact_cut (A := Y) N.prop.1 N.prop.2⟩,
    simple_quotient N.prop.1 N.prop.2 (proper_max N hN)⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
