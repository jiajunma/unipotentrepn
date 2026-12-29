import CombUnipotent.CountingProof.SymplecticTopology
import CombUnipotent.Analysis.OpenCellCompactQuadraticClassical

/-! # Connectedness of the real symplectic base

Use connectedness of the realification of the original group.
On its image one recovers the signed matrix by evaluating the real
operator on the standard basis. This gives the required continuous
inverse in the topology of the real symplectic subgroup.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Analysis.OpenCell.Compact.Symplectic

variable {n : ℕ}

def realAction (n : ℕ) (g : symp n) : V (balanced n) →L[ℝ] V (balanced n) :=
  asReal (LinearEquiv.refl ℝ _) (sympEquiv n g).val.toLinearMap

theorem realAction_apply (g : symp n) (v : V (balanced n)) :
    realAction n g v = projection _ g.val *ᵥ v := rfl

theorem realAction_cont (n : ℕ) : Continuous (realAction n) :=
  continuous_clm_apply.mpr fun v ↦ symp_eval_cont v

theorem realAction_range (n : ℕ) :
    Set.range (realAction n) =
      classicalImage (LinearEquiv.refl ℝ _) (symplecticSpace n).space := by
  ext T
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨(sympEquiv n g).val, (sympEquiv n g).property.1⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := (sympEquiv n).surjective
      ⟨g.val, by rw [symplectic_group]; exact g.property⟩
    exact ⟨x, by rw [realAction, hx]⟩

theorem realAction_preconnected (n : ℕ) : IsPreconnected (Set.range (realAction n)) := by
  rw [realAction_range]
  exact classical_connected rfl _ rfl

theorem realAction_injective (n : ℕ) : Function.Injective (realAction n) := by
  intro x y e
  apply (sympEquiv n).injective
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact DFunLike.congr_fun e v

theorem realAction_inverse_cont {E : Type*} [TopologicalSpace E] {f : E → symp n}
    (h : Continuous (realAction n ∘ f)) : Continuous f := by
  apply into_symp
  apply continuous_matrix
  intro i j
  have he : (fun t ↦ projection _ (f t).val i j) =
      fun t ↦ realAction n (f t) (Pi.single j 1) i := by
    funext t
    rw [realAction_apply, Matrix.mulVec_single_one]
    rfl
  rw [he]
  exact (continuous_apply i).comp (h.clm_apply continuous_const)

theorem symp_connected (n : ℕ) : ConnectedSpace (symp n) := by
  let f : Set.range (realAction n) → symp n := fun x ↦ Classical.choose x.property
  have hf : realAction n ∘ f = Subtype.val := funext fun x ↦ Classical.choose_spec x.property
  have hs : Function.Surjective f := by
    intro g
    exact ⟨⟨_, g, rfl⟩, realAction_injective n (congrFun hf ⟨_, g, rfl⟩)⟩
  have hc : Continuous f := realAction_inverse_cont (by rw [hf]; exact continuous_subtypeVal)
  let : PreconnectedSpace (Set.range (realAction n)) :=
    isPreconnected_iff_preconnectedSpace.mp (realAction_preconnected n)
  refine ConnectedSpace.mk (toPreconnectedSpace := ⟨?_⟩) inferInstance
  rw [← hs.range_eq]
  exact isPreconnected_range hc

end BMSZ.Counting.Metaplectic
