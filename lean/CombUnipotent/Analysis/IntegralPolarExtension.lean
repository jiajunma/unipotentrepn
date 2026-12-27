import CombUnipotent.Analysis.IntegralPolarChart

/-! # Linear extensions agreeing on the joint image and respecting the grading -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f g : V →ₗ[ℂ] W}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem grade_dim (hd : C.IsHoweDual D)
    (hf : f ∈ C.polarization D) (hg : g ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hl : ker g = ker (C.momentLeft D g))
    (he : C.momentLeft D f = C.momentLeft D g) (a : ℂ) :
    finrank ℂ (Grade D (ker (C.bilAdjoint D f)) a) =
    finrank ℂ (Grade D (ker (C.bilAdjoint D g)) a) := by
  have h := C.descent_grade_finrank D f hd hf hk a
  rw [he] at h
  exact Nat.add_left_cancel (h.symm.trans (C.descent_grade_finrank D g hd hg hl a))

theorem linear_extension (hd : C.IsHoweDual D)
    (hf : f ∈ C.polarization D) (hg : g ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hl : ker g = ker (C.momentLeft D g))
    (he : C.momentLeft D f = C.momentLeft D g) :
    ∃ e : W ≃ₗ[ℂ] W, (∀ x, e (f x) = g x) ∧ (∀ w, D.S (e w) = e (D.S w)) ∧
      (∀ w, C.bilAdjoint D g (e w) = C.bilAdjoint D f w) := by
  let u := Submodule.quotEquivOfEq (ker f) (ker g)
    (hk.trans ((congrArg LinearMap.ker he).trans hl.symm))
  let l (a) := LinearEquiv.ofFinrankEq _ _ (grade_dim hd hf hg hk hl he a)
  let i := chart hd hf hk
  let j := chart hd hg hl
  let e := i.symm.trans ((u.prodCongr ((l 1).prodCongr (l (-1)))).trans j)
  have ht (x : V) (y : Grade D (ker (C.bilAdjoint D f)) 1)
      (z : Grade D (ker (C.bilAdjoint D f)) (-1)) :
      e (f x + (y.val + z.val)) = g x + ((l 1 y).val + (l (-1) z).val) := by
    change j ((u.prodCongr ((l 1).prodCongr (l (-1)))) (i.symm (i ((ker f).mkQ x,y,z)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have ha (x : V) : e (f x) = g x := by simpa using ht x 0 0
  have hb (w : W) : ∃ x : V, ∃ y : Grade D (ker (C.bilAdjoint D f)) 1,
      ∃ z : Grade D (ker (C.bilAdjoint D f)) (-1), w = f x + (y.val + z.val) := by
    obtain ⟨⟨x,y,z⟩,rfl⟩ := i.surjective w
    obtain ⟨x,rfl⟩ := (ker f).mkQ_surjective x
    exact ⟨x,y,z,rfl⟩
  refine ⟨e,ha,?_,?_⟩
  · intro w
    obtain ⟨x,y,z,rfl⟩ := hb w
    rw [ht,map_add D.S,map_add D.S,map_add D.S,map_add D.S,
      (C.mem_polarization_iff D hd f).mp hf,(C.mem_polarization_iff D hd g).mp hg,
      Module.End.mem_eigenspace_iff.mp y.prop.2,Module.End.mem_eigenspace_iff.mp z.prop.2,
      Module.End.mem_eigenspace_iff.mp (l 1 y).prop.2,
      Module.End.mem_eigenspace_iff.mp (l (-1) z).prop.2,
      one_smul,one_smul,neg_one_smul,neg_one_smul]
    simpa only [map_neg,Submodule.coe_neg] using (ht (-C.S x) y (-z)).symm
  intro w
  obtain ⟨x,y,z,rfl⟩ := hb w
  rw [ht,map_add,map_add,map_add,map_add,mem_ker.mp y.prop.1,mem_ker.mp z.prop.1,
    mem_ker.mp (l 1 y).prop.1,mem_ker.mp (l (-1) z).prop.1,zero_add,add_zero,add_zero]
  exact DFunLike.congr_fun he.symm x

end BMSZ.ClassicalSpace.PolarOrbit
