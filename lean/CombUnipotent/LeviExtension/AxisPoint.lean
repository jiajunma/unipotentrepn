import CombUnipotent.LeviExtension.AxisLift
import CombUnipotent.LeviExtension.AxisCriterion
import Mathlib.RingTheory.Polynomial.Basic

/-! # Generation on a punctured axis from evaluation at its unit point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns
open MvPolynomial Punctured Module BMSZ.AC

variable {ι : Type} [Fintype ι] {r : ι → ℕ} {A : Submodule Plane (ι → Plane)}
  {u v : Plane} {p : Fin 2 → ℂ}

def FullAt (p : Fin 2 → ℂ) (A : Submodule Plane (ι → Plane)) : Prop :=
  ∀ w : ι → ℂ, ∃ y ∈ A, (fun i ↦ eval p (y i)) = w

theorem full_saturation (h : Coordinates u v p) (hg : GradedBlock r A) (he : FullAt p A) :
    Rees.saturation (algebraMap Plane (End Plane (ι → Plane)) u)
      (A ⊔ multiples v (ι → Plane)) = ⊤ := by
  classical
  let T := A ⊔ multiples v (ι → Plane)
  let f := algebraMap Plane (End Plane (ι → Plane)) u
  have hf : ∀ y ∈ T, f y ∈ T := fun _ hy ↦ T.smul_mem _ hy
  have hb (i : ι) : Pi.single i 1 ∈ Rees.saturation f T := by
    obtain ⟨y,hy,e⟩ := he (Pi.single i 1)
    obtain ⟨n,w,hw⟩ := basis_lift h hg hy i e
    apply (Rees.saturation_mem f T hf _).mpr
    refine ⟨n,?_⟩
    rw [show f ^ n = algebraMap Plane (End Plane (ι → Plane)) (u ^ n)
      from (map_pow _ _ _).symm,Module.algebraMap_end_apply]
    exact Submodule.mem_sup.mpr ⟨_,hw,_,⟨w,rfl⟩,sub_add_cancel _ _⟩
  apply top_unique
  intro z _
  have hz : z = ∑ i, z i • Pi.single i (1 : Plane) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · simp
  rw [hz]
  exact (Rees.saturation f T).sum_mem fun i _ ↦ (Rees.saturation f T).smul_mem _ (hb i)

theorem point_iff (h : Coordinates u v p) (hg : GradedBlock r A) :
    FullAt p A ↔ Covers u v A := by
  constructor
  · intro he x
    let T := A ⊔ multiples v (ι → Plane)
    let f := algebraMap Plane (End Plane (ι → Plane)) u
    have hf : ∀ y ∈ T, f y ∈ T := fun _ hy ↦ T.smul_mem _ hy
    refine ⟨⊤,Submodule.mem_top,inferInstance,fun y _ ↦ ?_⟩
    have hy : y ∈ Rees.saturation f T := by
      rw [show Rees.saturation f T = ⊤ from full_saturation h hg he]
      exact Submodule.mem_top
    obtain ⟨n,hn⟩ := (Rees.saturation_mem f T hf y).mp hy
    rw [show f ^ n = algebraMap Plane (End Plane (ι → Plane)) (u ^ n)
      from (map_pow _ _ _).symm,Module.algebraMap_end_apply] at hn
    obtain ⟨a,ha,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp hn
    refine ⟨n,z,Submodule.mem_top,?_⟩
    rw [← e,Module.algebraMap_end_apply,add_sub_cancel_right]
    exact ha
  · exact fun hg ↦ lifts_at_point hg p h.value h.zero

theorem point_surjective (h : Coordinates u v p) (hg : GradedBlock r A) :
    FullAt p A ↔ Function.Surjective (away u (inclusion v A)) :=
  (point_iff h hg).trans covers_iff

end BMSZ.Theory.LeviExtension.Columns
