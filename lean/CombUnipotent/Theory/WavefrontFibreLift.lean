import CombUnipotent.Theory.WavefrontAppendix
import CombUnipotent.Orbit.Reflections

/-! # Lifting the isotropic subspace in the lower rank branch -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable (hp : Isotropic C P)

/-- If the top kernel has the same dimension as the middle kernel,
the image of the latter in the isotropic subspace is all of it. -/
theorem middle_onto (hN : RealElement hp.adapted.space N)
    (ht : T ∈ hp.realTranslate N) (hd : finrank ℂ (ker T) = finrank ℂ (ker N)) :
    P ≤ (C.B.orthogonal P).map T := by
  obtain ⟨_,hk,hl⟩ := (hp.realTranslate_iff hN).mp ht
  let W := (ker N).map (middle C P).subtype
  have hW : finrank ℂ W = finrank ℂ (ker N) := by
    have he := Parabolic.dim_image (ker N) (middle C P).subtype
    rwa [Submodule.ker_subtype,bot_inf_eq,finrank_bot,add_zero] at he
  have hi : Disjoint P (ker T ⊓ W) := by
    apply Disjoint.mono (show P ≤ P ⊔ opposite C P from le_sup_left) _ hp.plane.compl.disjoint
    exact inf_le_right.trans (Submodule.map_subtype_le _ _)
  have hk' : P ⊔ (ker T ⊓ W) ≤ ker T :=
    sup_le (fun x hx ↦ LinearMap.mem_ker.mpr (hk x hx)) inf_le_left
  have hm : W.map T ≤ P := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have hv := hl u
    rw [LinearMap.mem_ker.mp hu,Submodule.coe_zero,sub_zero] at hv
    exact hv
  have he : W.map T = P := by
    apply Submodule.eq_of_le_of_finrank_le hm
    have hdim := Submodule.finrank_mono hk'
    rw [Hermitian.dim_sup hi,hd,← hW] at hdim
    have ht' := Parabolic.dim_image W T
    omega
  apply he.ge.trans
  exact Submodule.map_mono ((Submodule.map_subtype_le _ _).trans (middle_le C P))

end BMSZ.Theory.WavefrontRow.Incidence
