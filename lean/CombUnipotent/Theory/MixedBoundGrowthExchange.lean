import CombUnipotent.Theory.MixedBoundGrowthDrop

/-! # Transport of growth through an automorphism -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Module Submodule

variable {R : Type} [Ring R] [Algebra ℂ R] {I J : TwoSidedIdeal R}
  {V W : Submodule ℂ R} {n d : ℕ}


theorem Growth.transport (hg : Growth I d) (σ : R ≃ₐ[ℂ] R)
    (h : ∀ x ∈ I, σ x ∈ J) : Growth J d := by
  intro V hv h₁
  let e := σ.symm.toAlgHom.toLinearMap
  have he : 1 ≤ V.map e := Submodule.one_le.mpr
    ⟨1,Submodule.one_le.mp h₁,map_one σ.symm⟩
  obtain ⟨C,hC⟩ := hg _ (hv.map e) he
  let f := (space I).mapQ (space J) σ.toAlgHom.toLinearMap (fun x hx ↦ h x hx)
  refine ⟨C,fun n ↦ le_trans ?_ (hC n)⟩
  have hm : (image I (V.map e) n).map f = image J V n := by
    rw [image,image,← V.map_pow σ.symm.toAlgHom,← Submodule.map_comp,← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    change (space J).mkQ (σ (σ.symm x)) = _
    rw [σ.apply_symm_apply]
  have := finite I (hv.map e) n
  rw [size,← hm]
  exact Submodule.finrank_map_le _ _

end BMSZ.Theory.MixedBound
