import CombUnipotent.Howe.AlgebraicSchur

/-!
# Proper invariant relations between simple Harish-Chandra modules
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V X Y G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

structure Relation (M : HC s X) (N : HC s Y) where
  space : Submodule ℂ (X × Y)
  compact : ∀ g x y, (x,y) ∈ space → (M.K g x,N.K g y) ∈ space
  lie : ∀ Z x y, (x,y) ∈ space → (M.D Z x,N.D Z y) ∈ space
  proper : space ≠ ⊤
  first : ∃ x y, (x,y) ∈ space ∧ x ≠ 0
  last : ∃ x y, (x,y) ∈ space ∧ y ≠ 0

namespace Relation
variable {M : HC s X} {N : HC s Y} (R : Relation M N)

theorem total (hm : M.Irreducible) (x : X) : ∃ y, (x,y) ∈ R.space := by
  let U := R.space.map (LinearMap.fst ℂ X Y)
  have hi : M.Invariant U := by
    constructor
    · rintro g _ ⟨⟨u,v⟩,h,rfl⟩
      exact ⟨_,R.compact g u v h,rfl⟩
    rintro Z _ ⟨⟨u,v⟩,h,rfl⟩
    exact ⟨_,R.lie Z u v h,rfl⟩
  have he : U = ⊤ := by
    apply (hm.2 U hi).resolve_left
    obtain ⟨u,v,h,hu⟩ := R.first
    have hx : u ∈ U := ⟨(u,v),h,rfl⟩
    intro e
    rw [e] at hx
    exact hu hx
  have hx : x ∈ U := he.symm ▸ Submodule.mem_top
  obtain ⟨⟨u,v⟩,h,rfl⟩ := hx
  exact ⟨v,h⟩

theorem vertical (hm : M.Irreducible) (hn : N.Irreducible)
    {y : Y} (hy : (0,y) ∈ R.space) : y = 0 := by
  let U := R.space.comap (LinearMap.inr ℂ X Y)
  have hi : N.Invariant U := by
    constructor
    · intro g v hv
      change (0,N.K g v) ∈ R.space
      simpa only [map_zero] using R.compact g 0 v hv
    intro Z v hv
    change (0,N.D Z v) ∈ R.space
    simpa only [map_zero] using R.lie Z 0 v hv
  rcases hn.2 U hi with e|e
  · have h : y ∈ U := hy
    rw [e] at h
    exact h
  exfalso
  apply R.proper
  apply top_unique
  rintro ⟨x,z⟩ _
  obtain ⟨v,hv⟩ := R.total hm x
  have h : (0,z-v) ∈ R.space := show z-v ∈ U from e.symm ▸ Submodule.mem_top
  simpa using R.space.add_mem h hv

theorem graph (hm : M.Irreducible) (hn : N.Irreducible) :
    ∃ e : X ≃ₗ[ℂ] Y, Respects M N e.toLinearMap ∧ ∀ x y, (x,y) ∈ R.space → e x = y := by
  choose f hf using R.total hm
  have hu (x y) (h : (x,y) ∈ R.space) : f x = y :=
    sub_eq_zero.mp (R.vertical hm hn (by simpa using R.space.sub_mem (hf x) h))
  let F : X →ₗ[ℂ] Y := {
    toFun := f
    map_add' := fun x y ↦ hu _ _ (R.space.add_mem (hf x) (hf y))
    map_smul' := fun c x ↦ hu _ _ (R.space.smul_mem c (hf x)) }
  have hF : Respects M N F :=
    ⟨fun g x ↦ hu _ _ (R.compact g x _ (hf x)),fun Z x ↦ hu _ _ (R.lie Z x _ (hf x))⟩
  have h₀ : F ≠ 0 := by
    obtain ⟨x,y,h,hy⟩ := R.last
    exact fun e ↦ hy ((hu x y h).symm.trans (DFunLike.congr_fun e x))
  exact ⟨LinearEquiv.ofBijective F (hF.bijective hm hn h₀),hF,hu⟩

end Relation
end BMSZ.AC.HC
