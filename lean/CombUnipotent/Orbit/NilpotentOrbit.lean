import CombUnipotent.Orbit.AdjustForm
import CombUnipotent.Orbit.FlagSaturation
import CombUnipotent.Orbit.SpecialFlags

/-! # Nilpotent orbits under the complex isometry and special isometry groups -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Jordan HalfFlag

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {T S : Module.End ℂ V}
  {U : Module.End ℂ W} {xs : DualPart}

/-- Complex special conjugacy, imposing the determinant condition
only in the orthogonal case. -/
def SpecialOrbit (C : ClassicalSpace V) (T S : Module.End ℂ V) : Prop :=
  ∃ f ∈ C.isometryGroup, (C.ε = 1 → LinearMap.det f.toLinearMap = 1) ∧ ∀ x, S (f x) = f (T x)

theorem SpecialOrbit.space (h : SpecialOrbit C T S) :
    SpecialMove C C.isometryGroup (HalfFlag.space T) (HalfFlag.space S) := by
  obtain ⟨f,hf,hd,hs⟩ := h
  exact ⟨_,⟨f,hf,rfl,equivariant hs⟩,hd⟩

theorem SpecialOrbit.columns (h : SpecialOrbit C T S) (hc : HasColumns T xs) :
    HasColumns S xs := by
  obtain ⟨f,_,_,hf⟩ := h
  exact fun i ↦ (ranks_of_similar hf i).symm.trans (hc i)

theorem SpecialOrbit.skew (h : SpecialOrbit C T S) (ht : T ∈ C.g) : S ∈ C.g := by
  obtain ⟨f,hf,_,hs⟩ := h
  intro x y
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  rw [hs,hs,hf,hf]
  exact ht x y

theorem conjugate_by (C : ClassicalSpace V) (T : Module.End ℂ V)
    {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.isometryGroup) (hd : C.ε = 1 → LinearMap.det f.toLinearMap = 1) :
    SpecialOrbit C T (f.conj T) := by
  refine ⟨f,hf,hd,fun x ↦ ?_⟩
  change f (T (f.symm (f x))) = _
  rw [f.symm_apply_apply]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Over the complex numbers the ranks of the powers are complete
invariants for the full isometry group. -/
theorem nilpotent_isometry (he : C.ε = D.ε) (ht : T ∈ C.g) (hu : U ∈ D.g)
    (hc : HasColumns T xs) :
    (∃ f : V ≃ₗ[ℂ] W, (∀ x y, D.B (f x) (f y) = C.B x y) ∧ ∀ x, U (f x) = f (T x)) ↔
      HasColumns U xs := by
  constructor
  · rintro ⟨f,_,hf⟩; exact (similar_iff hc).mp ⟨f,hf⟩
  · intro hk
    obtain ⟨f,hf⟩ := (similar_iff hc).mpr hk
    obtain ⟨q,hq⟩ := SquareRoot.invertible (ratio_injective C D f)
    exact ⟨_,adjusted he ht hu hf hq⟩

/-- For a doubled diagram the orientation of the canonical space
distinguishes the two special orthogonal orbits. -/
theorem very_even_special (ht : T ∈ C.g) (hu : S ∈ C.g) (hc : HasColumns T (glRaw [] xs))
    (hs : xs.SortedGE) :
    SpecialOrbit C T S ↔ HasColumns S (glRaw [] xs) ∧
      SpecialMove C C.isometryGroup (HalfFlag.space T) (HalfFlag.space S) := by
  refine ⟨fun h ↦ ⟨h.columns hc,h.space⟩,?_⟩
  rintro ⟨hk,a,h,ha⟩
  obtain ⟨f,hf,he⟩ := (nilpotent_isometry rfl ht hu hc).mpr hk
  have hm : FlagMove C.isometryGroup (HalfFlag.space T) (HalfFlag.space S)
      (LinearMap.det f.toLinearMap) := ⟨f,hf,rfl,equivariant he⟩
  exact ⟨f,hf,fun hε ↦ (hm.unique h (null ht) (dim_half hc hs)).trans (ha hε),he⟩

end BMSZ.Orbit
