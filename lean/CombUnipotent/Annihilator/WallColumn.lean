import CombUnipotent.Annihilator.WallInclusion
import CombUnipotent.Annihilator.VermaIntegral
import CombUnipotent.Annihilator.VermaTransport

/-! # Surviving columns of the singular Verma matrix for every lattice
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem verma_embedding (ν : B.Weight) (a : R.positive) (k : ℕ)
    (hk : ν (R.coroot a.val) = (k : ℂ) + 1) :
    ∃ f : (Z.obj (R.reflect a ν)).V →ₗ[ℂ] (Z.obj ν).V, Function.Injective f ∧
      ∀ r v, f ((Z.obj (R.reflect a ν)).d r v) = (Z.obj ν).d r (f v) := by
  obtain ⟨x,hx,hr⟩ := R.integral_primitive a ν k hk
  obtain ⟨e,⟨_,he,_⟩,_⟩ := R.transport (R.presented_kernel ν)
    (R.presented_cyclic ν) (Z.kernel ν) (Z.cyclic ν)
  have h : R.relations (R.reflect a ν) ≤ PBW.relations (Z.obj ν) (e x) := by
    intro u hu
    change (Z.obj ν).d u (e x) = 0
    rw [← he,show (R.presented ν).d u x = 0 from hr hu,map_zero]
  obtain ⟨f,hi,_,hf⟩ := R.embed_vector (Z.kernel ν) (Z.cyclic ν)
    (Z.kernel (R.reflect a ν)) (Z.cyclic _) (e x) (fun he0 ↦ hx (e.injective (he0.trans (map_zero e).symm))) h
  exact ⟨f,hi,hf⟩

/-- The complete surviving-column identity in Counting v4, Lemma 3.15.
No assumption on singular multiplicities is used. -/
theorem wall_column (Q : R.Lattice) : Z.WallColumn Q :=
  Z.column_of_embeddings Q Z.verma_embedding

end BMSZ.Counting.Continuation.AV.Standards
