import CombUnipotent.Howe.DualLaws
import CombUnipotent.Howe.SmoothSubmodule

/-!
# Exactness of smooth duality

The image of the transpose is the annihilator in the specified
smooth dual. Use compact finite density inside that closed invariant
subspace, so every approximating vector annihilates the kernel.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

variable {A : ClassicalGroup} {d : A.CoverData} {X Y U V : Action A.G}
  {J : Pairing X.V U.V} {B : Pairing Y.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators Y) (operators V) B)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

open StarExact (restricted)

def kernelPerp (J : Pairing X.V U.V) : Submodule ℂ U.V where
  carrier := {u | ∀ x, f x = 0 → J x u = 0}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := by
    intro u v hu hv x hx
    rw [map_add,hu x hx,hv x hx,add_zero]
  smul_mem' := by
    intro c u hu x hx
    rw [map_smul,hu x hx,smul_zero]

include a hf in
theorem kernelPerp_invariant :
    IsClosed (kernelPerp f J : Set U.V) ∧
    ∀ g u, u ∈ kernelPerp f J → operators U g u ∈ kernelPerp f J := by
  constructor
  · have e : (kernelPerp f J : Set U.V) = ⋂ x : f.ker, {u | J x.val u = 0} := by
      ext u
      rw [Set.mem_iInter]
      exact ⟨fun h x ↦ h x.val x.prop,fun h x hx ↦ h ⟨x,hx⟩⟩
    rw [e]
    exact isClosed_iInter fun x ↦ isClosed_eq
      (a.pairing.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  intro g u hu x hx
  rw [a.pairing.adjoint]
  exact hu _ (by change f (X.act _ _) = 0;rw [hf,hx,map_zero])

theorem transpose_range (u : U.V) :
    u ∈ Set.range (a.transpose b f hf) ↔ ∀ x, f x = 0 → J x u = 0 := by
  constructor
  · rintro ⟨v,rfl⟩ x hx
    rw [transpose_pair,hx,map_zero,LinearMap.zero_apply]
  intro h
  let N : Invariant (operators U) := ⟨kernelPerp f J,kernelPerp_invariant a f hf⟩
  let σ := restricted (operators U) N.val N.prop.2
  have hm := Howe.SmoothTower.moderate_sub N a.right.toSmoothModerate
  have hsub : IsClosed {w : N.val | w.val ∈ Set.range (a.transpose b f hf)} :=
    (a.transpose_closed b f hf).preimage continuous_subtypeVal
  suffices hs : (⟨u,h⟩ : N.val) ∈ {w : N.val | w.val ∈ Set.range (a.transpose b f hf)} from hs
  refine closure_minimal ?_ hsub (hm.compact_dense _)
  intro w hw
  have e (g) (z) : N.val.subtypeL (σ g z) = operators U g (N.val.subtypeL z) := rfl
  obtain ⟨v,hv⟩ := a.finite_range b f hf (u := w.val) w.prop (FiniteOrbit.map N.val.subtypeL e hw)
  exact ⟨v,dual_separates (fun x ↦ (a.transpose_pair b f hf x v).trans (hv x).symm) a⟩

theorem transpose_exact {Z W : Action A.G} {C : Pairing Z.V W.V}
    (c : Contragredient d (operators Z) (operators W) C)
    (g : Y.V →L[ℂ] Z.V) (hg : Y.Intertwines Z g) (h : Function.Exact f g) :
    Function.Exact (b.transpose c g hg) (a.transpose b f hf) := by
  intro y
  rw [b.transpose_range c g hg]
  constructor
  · rintro h₀ x hx
    obtain ⟨v,rfl⟩ := (h x).mp hx
    rw [← a.transpose_pair b f hf,h₀,map_zero]
  intro hy
  refine a.pairing.right _ (fun x ↦ ?_)
  rw [transpose_pair]
  exact hy _ ((h _).mpr ⟨x,rfl⟩)

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
