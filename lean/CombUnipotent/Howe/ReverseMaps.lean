import CombUnipotent.Howe.GradeModel
import CombUnipotent.Howe.Commuting

/-!
# Vanishing in the reverse direction for compact intertwiners

In a finite dimensional representation average a projection onto an
invariant subspace. Applied to the kernel and image of an intertwiner
this constructs an equivariant partial inverse.
-/

noncomputable section
namespace BMSZ.Howe
open MeasureTheory Module

variable {K M : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [NeZero μ]
  [AddCommGroup M] [Module ℂ M] [UniformSpace M] [IsUniformAddGroup M]
  [PolynormableSpace ℂ M] [T2Space M] [CompleteSpace M] [FirstCountableTopology M]
  {π : K →* (M →L[ℂ] M)} (hc : ∀ x, Continuous fun k ↦ π k x)
  {A B : Submodule ℂ M} [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  (a : InvariantUnder π A) (b : InvariantUnder π B)

include μ hc

theorem compact_retraction (C : Submodule ℂ A) (hs : ∀ k x, x ∈ C → a.act k x ∈ C) :
    ∃ p : End ℂ A, a.Maps a p ∧ (∀ x, p x ∈ C) ∧ ∀ x ∈ C, p x = x := by
  have hi : C.map A.subtype ≤ A := by
    rintro _ ⟨x, _, rfl⟩
    exact x.prop
  have h : InvariantUnder π (C.map A.subtype) := by
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨a.act k x, hs k x hx, rfl⟩
  obtain ⟨T, ht, hm, he⟩ := compact_projection μ hc a h hi
  refine ⟨T.codRestrict A fun x ↦ hi (hm x), ht.restrict a _, fun x ↦ ?_,
    fun x hx ↦ Subtype.ext (he x ⟨x, hx, rfl⟩)⟩
  obtain ⟨z, hz, e⟩ := hm x
  change (⟨T x, hi (hm x)⟩ : A) ∈ C
  rwa [← show z = (⟨T x, hi (hm x)⟩ : A) from Subtype.ext e]

theorem partial_inverse (f : A →ₗ[ℂ] B) (hf : a.Maps b f) :
    ∃ g : B →ₗ[ℂ] A, b.Maps a g ∧ ∀ x, f (g (f x)) = f x := by
  obtain ⟨p, hp, hm, he⟩ := compact_retraction μ hc b (LinearMap.range f) (by
    rintro k _ ⟨x, rfl⟩
    exact ⟨_, hf k x⟩)
  obtain ⟨q, hq, hn, hr⟩ := compact_retraction μ hc a (LinearMap.ker f) (by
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

theorem reverse_zero (h : ∀ g : B →ₗ[ℂ] A, b.Maps a g → g = 0)
    (f : A →ₗ[ℂ] B) (hf : a.Maps b f) : f = 0 := by
  obtain ⟨g, hg, he⟩ := partial_inverse μ hc a b f hf
  apply LinearMap.ext
  intro x
  rw [h g hg] at he
  exact (he x).symm.trans (map_zero f)

end BMSZ.Howe
