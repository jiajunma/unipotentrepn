import CombUnipotent.Theory.WavefrontBranchTransport

/-! # Exact transport of the finite real flag set by arbitrary real conjugation -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable (hp : Isotropic C P)

theorem flag_transport {Q : Submodule ℂ V} {g : V ≃ₗ[ℂ] V} (hg : Conjugate C C X Y g)
    (hq : Q ∈ flags hp N X) :
    Q.map g.toLinearMap ∈ flags hp N Y := by
  obtain ⟨T,ht,h,hh,rfl⟩ := hq
  refine ⟨T,ht,_,hh.trans hg,?_⟩
  ext v
  simp only [Submodule.mem_map_equiv,LinearEquiv.trans_symm,LinearEquiv.trans_apply]

theorem flags_image {g : V ≃ₗ[ℂ] V} (hg : Conjugate C C X Y g) :
    flags hp N Y = (fun Q ↦ Q.map g.toLinearMap) '' flags hp N X := by
  ext Q
  refine ⟨fun h ↦ ⟨_,flag_transport hp hg.symm h,?_⟩,?_⟩
  · ext v
    simp only [Submodule.mem_map_equiv,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]
  rintro ⟨R,hR,rfl⟩
  exact flag_transport hp hg hR

theorem flags_conj (g : C.realGroup) (x : Chart V) :
    flags hp N (chart.symm (groupConj g x)) =
      (fun Q ↦ Q.map g.val.toLinearMap) '' flags hp N (chart.symm x) :=
  flags_image hp (groupConj_preserves g x)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
