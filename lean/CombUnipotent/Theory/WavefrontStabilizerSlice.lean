import CombUnipotent.Theory.WavefrontStabilizerReal

/-! # The inducing slice in every representative of its flag -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable (hp : Isotropic C P)
  {g : V ≃ₗ[ℂ] V} {M : Module.End ℂ (middle C P)}

theorem fixed_translate (hg : Conjugate C C X Y g) (hf : g ∈ fixSpace P)
    (hN : RealElement hp.adapted.space N) (hx : X ∈ hp.realTranslate N) :
    Y ∈ hp.realTranslate ((middleAction hp hg.toPreserves hf).conj N) := by
  let m := middleAction hp hg.toPreserves hf
  have hm := Conjugate.of_preserves (middleAction_preserves hp hg.toPreserves hf) N
  obtain ⟨hr,hu,hv⟩ := (hp.realTranslate_iff hN).mp hx
  have h₁ (x : V) (h : x ∈ P) : Y x = 0 := by
    obtain ⟨x,rfl⟩ := g.surjective x
    rw [hg.act,hu _ ((hf x).mp h),map_zero]
  apply (hp.realTranslate_iff (hm.realElement hN)).mpr
  refine ⟨hg.realElement hr,h₁,?_⟩
  intro v
  obtain ⟨u,rfl⟩ := m.surjective v
  have h₂ := h₁ _ (middleAction_mod hp hg.toPreserves hf u)
  rw [map_sub,sub_eq_zero,hg.act] at h₂
  have h₃ := (hf _).mpr (hv u)
  rw [map_sub] at h₃
  have h := P.add_mem h₃ (middleAction_mod hp hg.toPreserves hf (N u))
  rw [sub_add_sub_cancel] at h
  change Y (m u) - ((m.conj N) (m u)).val ∈ P
  rw [← h₂,hm.act]
  exact h

theorem fixed_induction (hg : Conjugate C C X Y g) (hf : g ∈ fixSpace P)
    (hN : RealElement hp.adapted.space N) (hx : X ∈ hp.realInductionSet N) :
    Y ∈ hp.realInductionSet N := by
  obtain ⟨M,⟨f,h⟩,ht⟩ := hx
  have hm := Conjugate.of_preserves (middleAction_preserves hp hg.toPreserves hf) M
  exact ⟨_,⟨_,h.trans hm⟩,fixed_translate hp hg hf (h.realElement hN) ht⟩

theorem fixed_flag (hN : RealElement hp.adapted.space N)
    (hq : P ∈ flags hp N X) : X ∈ hp.realInductionSet N := by
  obtain ⟨T,ht,g,hg,hg'⟩ := hq
  have h : g ∈ fixSpace P := by
    intro x
    rw [← hg',Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    rw [hg']
  exact fixed_induction hp hg h hN ht

end BMSZ.Theory.WavefrontRow.Incidence.Germs
