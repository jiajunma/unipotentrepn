import CombUnipotent.Cayley.ComplexTriple

/-! # Uniqueness up to the full complex isometry group in (9.3) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace JM
open Analysis
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} {xs : DualPart}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  {σ : Sl →ₗ⁅ℂ⁆ Module.End ℂ W} {f : V ≃ₗ[ℂ] W}

def Respects (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : Sl →ₗ⁅ℂ⁆ Module.End ℂ W)
    (f : V ≃ₗ[ℂ] W) : Prop :=
  ∀ a x, σ a (f x) = f (ρ a x)

theorem Respects.symm (h : Respects ρ σ f) : Respects σ ρ f.symm := by
  intro a y
  apply f.injective
  rw [LinearEquiv.apply_symm_apply,← h,LinearEquiv.apply_symm_apply]

def Equivalent (C : ClassicalSpace V) (ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ g ∈ C.isometryGroup, Respects ρ π g

theorem full {h : Skew C ρ} {k : Skew C π} {u : Module.End ℂ V}
    (hu : Frame.Links h.frame k.frame u) : ∀ a x, π a (u x) = u (ρ a x) := by
  have a₁ : ∀ x, π Sl.H (u x) = u (ρ Sl.H x) := delta_zero.mp hu.h
  have a₂ : ∀ x, π Sl.E (u x) = u (ρ Sl.E x) := delta_zero.mp hu.e
  have a₃ : ∀ x, π Sl.F (u x) = u (ρ Sl.F x) := delta_zero.mp hu.f
  intro a x
  rw [← Sl.entries a,Sl.expansion]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a₁,a₂,a₃]

variable [FiniteDimensional ℂ V]

theorem isometric_bijective {u : Module.End ℂ V}
    (hu : ∀ x y, C.B (u x) (u y) = C.B x y) : Function.Bijective u := by
  have hi : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply C.nondegenerate.1
    intro y
    rw [← hu,hx,map_zero,LinearMap.zero_apply]
  exact ⟨hi,injective_iff_surjective.mp hi⟩

theorem unique_E (h : Skew C ρ) (k : Skew C π)
    (ho : π Sl.E ∈ KS.orbit C.isometryGroup (ρ Sl.E)) : Equivalent C ρ π := by
  obtain ⟨g,hg,ha⟩ := ho
  have he : delta h.frame.E k.frame.E g.toLinearMap = 0 := delta_zero.mpr (KS.conj_eq.mp ha)
  obtain ⟨v,hv,hd⟩ := Frame.project he
  have hf := hv.isometry he hd hg
  exact ⟨LinearEquiv.ofBijective v (isometric_bijective hf),hf,full hv⟩

theorem unique_e (h : Skew C ρ) (k : Skew C π)
    (ho : π Sl.e ∈ KS.orbit C.isometryGroup (ρ Sl.e)) : Equivalent C ρ π := by
  apply unique_E h k
  simpa only [act_e,KS.orbit,Set.mem_ofPred_eq,map_smul,smul_right_inj I_ne_zero] using ho

theorem unique_X (h : Skew C ρ) (k : Skew C π)
    (ho : π Sl.X ∈ KS.orbit C.isometryGroup (ρ Sl.X)) : Equivalent C ρ π :=
  unique_e h k (KS.trans h.orbit (KS.trans ho (KS.symm k.orbit)))

theorem equivalent_iff (h : Skew C ρ) (k : Skew C π) (hc : HasColumns (ρ Sl.E) xs) :
    Equivalent C ρ π ↔ HasColumns (π Sl.E) xs := by
  constructor
  · rintro ⟨g,_,hg⟩
    exact (Jordan.similar_iff hc).mp ⟨g,hg Sl.E⟩
  · intro he
    obtain ⟨g,hg,ha⟩ := (nilpotent_isometry rfl (h _) (k _) hc).mpr he
    exact unique_E h k ⟨g,hg,KS.conj_eq.mpr ha⟩

end JM

end BMSZ.Cayley
