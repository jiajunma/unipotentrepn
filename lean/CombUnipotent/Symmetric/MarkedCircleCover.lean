import CombUnipotent.Symmetric.MarkedCircleTorus

/-! # The maximal compact subgroup on the determinant double cover -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Det

variable {n : ℕ} (x : Marked n)

theorem determinant_continuous : Continuous x.determinant := by
  change Continuous (fun z : x.torus true ↦ ∏ i, z.val i)
  exact continuous_finsetProd (f := fun i (z : x.torus true) ↦ z.val i) Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_subtypeVal

theorem detCover_closed : IsClosed (x.detCover : Set (x.torus true × ℂˣ)) :=
  isClosed_eq (continuous_snd.pow 2) (x.determinant_continuous.comp continuous_fst)

theorem project_continuous : Continuous (project x) :=
  continuous_fst.comp continuous_subtypeVal

def circleCover : Subgroup x.detCover := (x.circleGroup true).comap (project x)

theorem mem_circleCover (g : x.detCover) :
    g ∈ x.circleCover ↔ project x g ∈ x.circleGroup true := Iff.rfl

theorem deck_mem_circleCover : deck x ∈ x.circleCover := (x.circleGroup true).one_mem

theorem phase_norm_of_circle {g : x.detCover} (hg : g ∈ x.circleCover) : ‖phase x g‖ = 1 := by
  have hs : ‖phase x g‖ ^ 2 = 1 := by
    rw [← norm_pow, phase_sq, determinant_val, norm_prod]
    exact Finset.prod_eq_one fun i _ ↦ (x.mem_circleGroup true _).mp hg i
  nlinarith [norm_nonneg (phase x g)]

theorem circleCover_compact : IsCompact (x.circleCover : Set x.detCover) := by
  have h := x.detCover_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((x.circle_compact true).prod compact_units)
  have he : (x.circleCover : Set x.detCover) = Subtype.val ⁻¹'
      ((x.circleGroup true : Set (x.torus true)) ×ˢ {z : ℂˣ | ‖(z : ℂ)‖ = 1}) := by
    ext g
    exact ⟨fun hg ↦ ⟨hg, x.phase_norm_of_circle hg⟩, And.left⟩
  rw [he]
  exact h

theorem compact_le_circleCover {H : Subgroup x.detCover} (hH : IsCompact (H : Set x.detCover)) :
    H ≤ x.circleCover := by
  have h : IsCompact (H.map (project x) : Set (x.torus true)) :=
    hH.image x.project_continuous
  exact Subgroup.map_le_iff_le_comap.mp (x.compact_le_circle true h)

theorem maximal_compact_cover :
    IsGreatest {H : Subgroup x.detCover | IsCompact (H : Set x.detCover)} x.circleCover :=
  ⟨x.circleCover_compact, fun _ hH ↦ x.compact_le_circleCover hH⟩

end BMSZ.Counting.Symmetric.Marked
