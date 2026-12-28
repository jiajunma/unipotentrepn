import CombUnipotent.Theory.WavefrontFibreFlags

/-! # Every inducing flag over a top element comes from its centralizer -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable (hp : Isotropic C P) {g : V ≃ₗ[ℂ] V}
  (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hN : RealElement hp.adapted.space N) (hc : HasColumns N ys)
  (hx : X ∈ hp.realInductionSet N) (hg : Conjugate C C X T g)
  (ht : HasColumns X (induceComplex s (finrank ℂ P) ys))

include hs hk hN hc ht in
theorem flag_surjective : Function.Surjective (flag hp hx hg) := by
  rintro ⟨_,Y,hy,g',hg',rfl⟩
  obtain ⟨f,hf,hP⟩ := align hp hs hk hN hc hy hx ⟨_,hg'.trans hg.symm⟩ ht
  have ha := (hf.symm.trans hg').trans hg.symm
  let a : realCentralizer C X :=
    ⟨(f.symm.trans g').trans g.symm,⟨ha.form,ha.real⟩,ha.act⟩
  refine ⟨a,Subtype.ext ?_⟩
  change P.map (a.val.trans g).toLinearMap = P.map g'.toLinearMap
  rw [map_eq]
  intro x
  simp only [a,LinearEquiv.trans_symm,LinearEquiv.trans_apply,LinearEquiv.symm_symm,
    g.apply_symm_apply,g'.symm_apply_apply]
  exact hP x

end BMSZ.Theory.WavefrontRow.Incidence
