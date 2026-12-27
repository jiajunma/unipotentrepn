import CombUnipotent.Analysis.StarClosureFull
import CombUnipotent.Analysis.PositiveRallis

/-! # The first stage of a double quotient from irreducibility -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open Topology

variable {E U G H : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℂ E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {a : H → E →L[ℂ] E} {b : G → E →L[ℂ] E} {q : E →L[ℂ] U} {r : G → U →L[ℂ] U}

def residual (a : H → E →L[ℂ] E) (b : G → E →L[ℂ] E)
    (hc : ∀ g h x, b g (a h x) = a h (b g x)) (g : G) :
    (E ⧸ relations a) →ₗ[ℂ] (E ⧸ relations a) :=
  (induced a b hc g).toLinearMap

@[simp] theorem residual_mk (hc : ∀ g h x, b g (a h x) = a h (b g x)) (g : G) (x : E) :
    residual a b hc g ((relations a).mkQ x) = (relations a).mkQ (b g x) := rfl

theorem stage_of_irreducible
    (hc : ∀ g h x, b g (a h x) = a h (b g x))
    (hi : Positive.Irreducible (residual a b hc)) (hs : Function.Surjective q)
    (ho : IsOpenMap q) (hk : IsClosed (q.ker : Set E))
    (ha : ∀ h x, q (a h x) = q x) (hb : ∀ g x, q (b g x) = r g (q x))
    {x : E} (hx : q x ≠ 0) : Stage a b q r := by
  have hle := relations_le_ker a q.toLinearMap hk ha
  let f := (relations a).liftQ q.toLinearMap hle
  have hf : IsClosed (f.ker : Set (E ⧸ relations a)) :=
    (relations a).isQuotientMap_mkQ.isClosed_preimage.mp hk
  have ht (g : G) (z : E ⧸ relations a) (hz : z ∈ f.ker) : residual a b hc g z ∈ f.ker := by
    obtain ⟨y,rfl⟩ := (relations a).mkQ_surjective z
    change q (b g y) = 0
    rw [hb,show q y = 0 from hz,map_zero]
  refine ⟨hs,ho,le_antisymm ?_ hle,hb⟩
  intro y hy
  rcases hi f.ker hf ht with h|h
  · have he : (relations a).mkQ y ∈ f.ker := hy
    rw [h,Submodule.mem_bot] at he
    exact (Submodule.Quotient.mk_eq_zero _).mp he
  · have he : (relations a).mkQ x ∈ f.ker := by rw [h]; trivial
    exact (hx he).elim

theorem Stage.iso (d : Stage a b q r)
    (hc : ∀ g h x, b g (a h x) = a h (b g x)) :
    ∃ e : (E ⧸ relations a) ≃L[ℂ] U,
      (∀ x, e ((relations a).mkQ x) = q x) ∧
      ∀ g z, e (residual a b hc g z) = r g (e z) := by
  let f := (relations a).liftQL q d.ker.ge
  have hf : IsQuotientMap f :=
    IsQuotientMap.of_comp (relations a).continuous_mkQ f.continuous
      (d.opens.isQuotientMap q.continuous d.onto)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (relations a).mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← d.ker]
    exact hz
  let e := LinearEquiv.ofBijective f.toLinearMap ⟨hi,hf.surjective⟩
  have he : Continuous e.symm := hf.continuous_iff.mpr (by
    change Continuous (e.symm ∘ e)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact continuous_id)
  refine ⟨⟨e,f.continuous,he⟩,fun _ ↦ rfl,fun g z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (relations a).mkQ_surjective z
  exact d.intertwines g x

end BMSZ.Analysis.StarExact
