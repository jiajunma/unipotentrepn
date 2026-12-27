import CombUnipotent.Unitary.HermitianSplit

/-! # Classification of nondegenerate Hermitian spaces by their two inertia indices -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian

def Preserves (Q : Hermitian V) (R : Hermitian W) (e : V ≃ₗ[ℂ] W) : Prop :=
  ∀ x y, R.B (e x) (e y) = Q.B x y

theorem Preserves.symm {e : V ≃ₗ[ℂ] W} (h : Preserves Q R e) : Preserves R Q e.symm := by
  intro x y
  rw [← h,e.apply_symm_apply,e.apply_symm_apply]

theorem Preserves.trans {e : V ≃ₗ[ℂ] W} (h : Preserves Q R e)
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {L : Hermitian Z}
    {f : W ≃ₗ[ℂ] Z} (k : Preserves R L f) : Preserves Q L (e.trans f) :=
  fun x y ↦ (k (e x) (e y)).trans (h x y)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Preserves.indices {e : V ≃ₗ[ℂ] W} (h : Preserves Q R e)
    {P : Submodule ℂ V} {U : Submodule ℂ W} (hm : ∀ x, x ∈ P ↔ e x ∈ U) :
    Q.indices P = R.indices U := by
  suffices ∀ δ, Q.index δ P = R.index δ U from Prod.ext (this 1) (this (-1))
  intro δ
  apply le_antisymm
  · exact monotone δ e.toLinearMap (fun x hx ↦ (hm x).mp hx)
      fun x _ ↦ congrArg Complex.re (h x x).symm
  · refine monotone δ e.symm.toLinearMap ?_ ?_
    · intro y hy
      exact (hm _).mpr (by simp [hy])
    · exact fun y _ ↦ congrArg Complex.re (h.symm y y).symm

theorem classify (h : Regular Q) (k : Regular R) :
    (∃ e, Preserves Q R e) ↔ Q.indices ⊤ = R.indices ⊤ := by
  refine ⟨fun ⟨_,he⟩ ↦ he.indices fun _ ↦ Iff.rfl,fun he ↦ ?_⟩
  obtain ⟨s⟩ := split h
  obtain ⟨t⟩ := split k
  have hd := s.dims.trans (he.trans t.dims.symm)
  obtain ⟨e,pe⟩ := definite s.pos t.pos one_ne_zero (congrArg Prod.fst hd)
  obtain ⟨f,pf⟩ := definite s.neg t.neg (by simp) (congrArg Prod.snd hd)
  refine ⟨s.assemble.symm.trans ((e.prodCongr f).trans t.assemble),fun x y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := s.assemble.surjective x
  obtain ⟨y,rfl⟩ := s.assemble.surjective y
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,t.form,s.form]
  exact congrArg₂ (· + ·) (pe _ _) (pf _ _)

end Isometry

end BMSZ.TypeA.Induction
