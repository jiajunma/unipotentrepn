import CombUnipotent.Theory.WavefrontFourierSplit

/-! # The retained diagonal is the embedded real Levi component -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem symm_first (x : P) : hp.coordinates.symm x.val = (x,0,0) := by
  apply hp.coordinates.injective
  rw [LinearEquiv.apply_symm_apply]
  simp [coordinates_apply]

theorem symm_middle (x : middle C P) : hp.coordinates.symm x.val = (0,x,0) := by
  apply hp.coordinates.injective
  rw [LinearEquiv.apply_symm_apply]
  simp [coordinates_apply]

theorem symm_last (x : opposite C P) : hp.coordinates.symm x.val = (0,0,x) := by
  apply hp.coordinates.injective
  rw [LinearEquiv.apply_symm_apply]
  simp [coordinates_apply]

theorem keep_twice (T : Module.End ℂ V) :
    keepBlocks hp (keepBlocks hp T) = keepBlocks hp T := by
  ext x
  change blockPart hp (blockPart hp T) x = blockPart hp T x
  simp only [blockPart,coe_mk,AddHom.coe_mk,LinearEquiv.symm_apply_apply,
    symm_first,symm_middle,symm_last]

theorem keep_first (T : Module.End ℂ V) : ∀ x ∈ P, keepBlocks hp T x ∈ P := by
  intro x hx
  have e : hp.coordinates (⟨x,hx⟩,0,0) = x := by simp [coordinates_apply]
  rw [← e,diagonal_axes]
  simp only [LinearMap.add_apply,mul_apply_eq_comp,firstAxis_coord,middleAxis_coord,lastAxis_coord,
    Submodule.coe_zero,map_zero,add_zero]
  exact (hp.coordinates.symm (T x)).1.prop

theorem diagonal_of_fixed (h : T ∈ C.g) (he : keepBlocks hp T = T) :
    ∃ A Y, T = hp.diagonal A Y := by
  have ht : ∀ x ∈ P, T x ∈ P := he ▸ keep_first hp T
  have hd := hp.mid_skew h ht
  have hu := (Levi.fibre_iff (hp.diagonal_skew (T.restrict ht) hd)).mp
    (hp.diagonal_fibre h ht)
  have hv := keep_strict hp hu
  rw [map_sub,he,keep_diagonal,sub_eq_zero] at hv
  exact ⟨_,_,hv⟩

theorem keep_member (h : RealElement C T) :
    chart (keepBlocks hp T) ∈ realBlocks hp := by
  have hd := keep_skew hp h.skew
  change Block hp (chart _)
  unfold Block
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨⟨hd,keep_real hp h.real⟩,diagonal_of_fixed hp hd (keep_twice hp _)⟩

theorem split_real (h : RealElement C T) :
    ∃ D X Y : Module.End ℂ V, chart D ∈ realBlocks hp ∧
      chart X ∈ realRadical C P ∧ chart Y ∈ realRadical C P ∧ T = D + X + C.theta Y :=
  ⟨_,_,_,keep_member hp h,upper_member hp h,
    upper_member hp ⟨C.theta_mem_g h.skew,C.theta_real h.real⟩,(split_end hp T).symm⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
