import CombUnipotent.Analysis.IntegralTangentCorrection
import CombUnipotent.Analysis.IntegralThetaRank

/-! # Nondegeneracy over the open target orbit without assuming it -/

noncomputable section
namespace BMSZ.ClassicalSpace.MomentTangent
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f b : V →ₗ[ℂ] W}

open BMSZ.Analysis.SectionTen.Moment

variable {xs : DualPart}

theorem adjoint_rank_le (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :
    finrank ℂ (C.bilAdjoint D f).range ≤ finrank ℂ f.range := by
  rw [← f.finrank_range_dualMap_eq_finrank_range]
  let q := (C.B.flip.toDual C.nondegenerate.flip).symm.toLinearMap
  exact (Submodule.finrank_mono
    (range_comp_le_range (f.dualMap.rangeRestrict.comp D.B.flip)
      (q.comp f.dualMap.range.subtype))).trans (finrank_range_le _)

theorem adjoint_rank (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    finrank ℂ (C.bilAdjoint D f).range = finrank ℂ f.range := by
  apply le_antisymm (adjoint_rank_le C D f)
  have hh := adjoint_rank_le D C (C.bilAdjoint D f)
  rwa [bilAdjoint_bilAdjoint C D hd,LinearMap.range_neg] at hh

theorem sylvester (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    finrank ℂ f.range ≤ finrank ℂ (C.momentRight D f).range + finrank ℂ f.ker := by
  let R := (C.bilAdjoint D f).range
  have hk : finrank ℂ (f.domRestrict R).ker ≤ finrank ℂ f.ker := by
    let j : (f.domRestrict R).ker →ₗ[ℂ] f.ker :=
      (R.subtype.comp (f.domRestrict R).ker.subtype).codRestrict _
        (fun y ↦ mem_ker.mpr (mem_ker.mp y.prop))
    exact finrank_le_finrank_of_injective (f := j)
      (fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : f.ker ↦ z.val) h)))
  have he := (f.domRestrict R).finrank_range_add_finrank_ker
  rw [momentRight,range_comp,← range_domRestrict]
  rw [← adjoint_rank hd f]
  exact he.symm.le.trans (Nat.add_le_add_left hk _)

theorem source_columns
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) :
    HasColumns (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)) := by
  rintro (_|n)
  · rw [Orbit.rank_zero,List.drop_zero,DualPart.momentDescent,DualPart.sum_addFirst]
    rcases h with hh | ⟨hh,_⟩ <;> omega
  apply le_antisymm (hy _)
  rw [tail_drop,← hx]
  exact transfer_rank (C.bilAdjoint D f) f (n+1)

theorem rank_kernel (hd : C.IsHoweDual D) (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (he : xs.getD 0 0 = xs.getD 1 0) :
    ker f = ker (C.momentLeft D f) := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · intro x hx
    change C.bilAdjoint D f (f x) = 0
    rw [mem_ker.mp hx,map_zero]
  have h₀ := drop_step xs 0
  have h₁ := drop_step xs 1
  have hn := hx.size
  have h₂ := hx 1
  have h₃ := hy 1
  rw [powerRank,pow_one] at h₂ h₃
  rw [tail_drop xs (finrank ℂ W) 0] at h₃
  have hs := sylvester hd f
  have hf := f.finrank_range_add_finrank_ker
  have hx' := (C.momentLeft D f).finrank_range_add_finrank_ker
  simp only [List.drop_zero,Nat.reduceAdd] at h₀ h₁ h₃
  omega

omit [FiniteDimensional ℂ W] in
theorem kernel_le (hx : HasColumns (C.momentLeft D f) xs)
    (hk : ker f = ker (C.momentLeft D f)) (he : xs.getD 0 0 = xs.getD 1 0) :
    ker f ≤ range (C.momentLeft D f) := by
  rw [hk]
  rw [hx.height,hx.height,column,column,pow_zero,pow_one] at he
  have hr : range (1 : Module.End ℂ V) = ⊤ := LinearMap.range_id
  rw [hr,inf_top_eq] at he
  have hh : ker (C.momentLeft D f) ⊓ range (C.momentLeft D f) = ker (C.momentLeft D f) :=
    Submodule.eq_of_le_of_finrank_le inf_le_left he.le
  exact hh.ge.trans inf_le_right

end BMSZ.ClassicalSpace.MomentTangent
