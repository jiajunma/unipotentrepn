import CombUnipotent.Howe.AlgebraicRetraction

/-!
# Reversal of compact intertwiners in finite algebraic subspaces
-/

noncomputable section
namespace BMSZ.AC.Orbits
open Module MeasureTheory Analysis.SectionTen.Moment.Fock Howe

variable {K H X : Type} [Group K] [Group H] [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  {π : K →* (X →L[ℂ] X)} {σ : H →* (X →L[ℂ] X)}
  {A B D : Submodule ℂ X}

def Tested (π : K →* (X →L[ℂ] X)) : Prop :=
  ∀ x, FiniteMap fun k ↦ π k x

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (hc : Tested π)
  (a : InvariantUnder π A) (b : InvariantUnder π B)

include hc in
theorem retract (C : Submodule ℂ A) (hs : ∀ k x, x ∈ C → a.act k x ∈ C) :
    ∃ p : End ℂ A, a.Maps a p ∧ (∀ x, p x ∈ C) ∧ ∀ x ∈ C, p x = x := by
  let ρ : K →* End ℂ A :=
    { toFun := a.act
      map_one' := LinearMap.ext a.act_one
      map_mul' k l := LinearMap.ext (a.act_mul k l) }
  have hr : LocallyFinite ρ := by
    intro x
    apply FiniteMap.of_finite ⊤ (fun _ ↦ Submodule.mem_top)
    intro L
    obtain ⟨D,hD⟩ := L.exists_extend (p := A)
    rw [← hD]
    exact (hc x.val).scalar D
  exact projection hr C hs

include hc
theorem inverse_map (f : A →ₗ[ℂ] B) (hf : a.Maps b f) :
    ∃ g : B →ₗ[ℂ] A, b.Maps a g ∧ ∀ x, f (g (f x)) = f x := by
  obtain ⟨p, hp, hm, he⟩ := retract hc b (LinearMap.range f) (by
    rintro k _ ⟨x, rfl⟩
    exact ⟨_, hf k x⟩)
  obtain ⟨q, hq, hn, hr⟩ := retract hc a (LinearMap.ker f) (by
    intro k x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hf, hx, map_zero])
  obtain ⟨v, hv⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let u := v.comp (p.codRestrict _ hm)
  have hu (y) : f (u y) = p y :=
    congrArg Subtype.val (DFunLike.congr_fun hv (p.codRestrict _ hm y))
  let w := LinearMap.id (R := ℂ) (M := A) - q
  have hw (x) : f (w x) = f x := by
    change f (x - q x) = _
    rw [map_sub, LinearMap.mem_ker.mp (hn x), sub_zero]
  refine ⟨w.comp u, ?_, fun x ↦ (hw _).trans ((hu _).trans (he _ (LinearMap.mem_range_self f x)))⟩
  intro k y
  have hk : u (b.act k y) - a.act k (u y) ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, hu, hf, hu, hp, sub_self]
  have hz : w (u (b.act k y) - a.act k (u y)) = 0 := sub_eq_zero.mpr (hr _ hk).symm
  rw [map_sub, sub_eq_zero] at hz
  refine hz.trans ?_
  change a.act k (u y) - q (a.act k (u y)) = a.act k (u y - q (u y))
  rw [hq, map_sub]

theorem reverse_vanishing (h : ∀ g : B →ₗ[ℂ] A, b.Maps a g → g = 0)
    (f : A →ₗ[ℂ] B) (hf : a.Maps b f) : f = 0 := by
  obtain ⟨g, hg, he⟩ := inverse_map hc a b f hf
  apply LinearMap.ext
  intro x
  rw [h g hg] at he
  exact (he x).symm.trans (map_zero f)

end BMSZ.AC.Orbits
