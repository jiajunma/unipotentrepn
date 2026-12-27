import CombUnipotent.Theory.FineStageOuter

/-! # Compute the compact pullback square for the nested real flags -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard project)
open GLPrincipal (Factors upper)
open FineMatrix (Frame Model)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)
variable {W : Subgroup (Factors b)}

open Matrix

/-- Coordinates of the ordinary maximal compact of the product of
the real general linear groups. -/
def StandardCompact (W : Subgroup (Factors b)) : Prop :=
  ∀ u, u ∈ W ↔ ∀ j, (u j).valᵀ = (u j).inv

theorem assemble (g : Factors b) (hg : ∀ j, (g j).valᵀ = (g j).inv) :
    ∃ q : standard b ℝ, FineExterior.Orth q ∧ project b ℝ q = g := by
  let A : GL (Slots b) ℝ := {
    val := blockDiagonal' fun i ↦ (g i).val
    inv := blockDiagonal' fun i ↦ (g i).inv
    val_inv := by
      rw [← blockDiagonal'_mul]
      simp only [Units.val_inv]
      exact blockDiagonal'_one
    inv_val := by
      rw [← blockDiagonal'_mul]
      simp only [Units.inv_val]
      exact blockDiagonal'_one }
  have ha : A ∈ standard b ℝ := by
    intro i j hij
    exact blockDiagonal'_apply_ne (fun j ↦ (g j).val) i.2 j.2 (ne_of_gt hij)
  refine ⟨⟨A,ha⟩,?_,?_⟩
  · change (blockDiagonal' fun i ↦ (g i).val)ᵀ = blockDiagonal' fun i ↦ (g i).inv
    rw [blockDiagonal'_transpose]
    simp only [hg]
  · funext i
    apply Units.ext
    exact congrFun (blockDiag'_blockDiagonal' (fun j ↦ (g j).val)) i

variable (hw : StandardCompact W)

/-- The block projection on the compact intersection. -/
def quotient (hw : StandardCompact W) :
    (D.parabolic F e).comap D.compact.subtype →* W :=
  ((project b ℝ).comp (D.compactLevi F e)).codRestrict W fun h ↦ by
    rw [hw]
    intro j
    change ((D.compactLevi F e h).val.val.blockDiag' j)ᵀ =
      (D.compactLevi F e h).val.inv.blockDiag' j
    rw [← blockDiag'_transpose,D.compactLevi_orth F e h]

theorem quotient_onto : Function.Surjective (quotient D F e hw) := by
  intro w
  obtain ⟨q,hq,he⟩ := assemble w.val ((hw w.val).mp w.property)
  obtain ⟨k,hk⟩ := D.compactLevi_onto F e q hq
  refine ⟨k,Subtype.ext ?_⟩
  change project b ℝ (D.compactLevi F e k) = w.val
  rw [hk,he]

theorem quotient_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : D.Coefficients) : Continuous (quotient D F e hw) := by
  apply continuous_induced_rng.mpr
  exact (FineRefine.blocks_continuous D F e hc).comp
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)

/-- Projection of the refined compact intersection to the
intersection inside the real Levi factor. -/
def inner (hw : StandardCompact W) :
    FineRefine.intersection D F e →* (upper b).comap W.subtype :=
  ((quotient D F e hw).comp (FineRefine.into D F e)).codRestrict _ fun k ↦
    FineRefine.compact_thin D F e k

/-- The two compact subgroups form a pullback over the compact
product of real linear groups. -/
theorem square : Square (quotient D F e hw) ((upper b).comap W.subtype).subtype
    (FineRefine.into D F e) (inner D F e hw) where
  onto := quotient_onto D F e hw
  commute _ := rfl
  lift k u h := by
    have hm : k.val.val ∈ FineRefine.minimal D F e := by
      apply (FineRefine.mem_minimal D F e (FineSections.toParabolic _ _ k)).mpr
      change (quotient D F e hw k).val ∈ upper b
      rw [h]
      exact u.property
    exact ⟨⟨k.val,hm⟩,rfl,Subtype.ext h⟩

end BMSZ.Theory.FineStage
