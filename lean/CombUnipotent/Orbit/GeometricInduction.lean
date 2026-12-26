import CombUnipotent.Orbit.LeviGeometry

/-! # Geometric induction by dense intersection with the parabolic locus -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Zariski

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {xs bs : DualPart}
  {T S U : Module.End ℂ V} {A : Set (Module.End ℂ V)}

theorem SpecialOrbit.refl (C : ClassicalSpace V) (T : Module.End ℂ V) : SpecialOrbit C T T :=
  ⟨1,C.isometryGroup.one_mem,fun _ ↦ det_id,fun _ ↦ rfl⟩

theorem SpecialOrbit.trans (h : SpecialOrbit C T S) (k : SpecialOrbit C S U) :
    SpecialOrbit C T U := by
  obtain ⟨f,hf,ha,hi⟩ := h
  obtain ⟨g,hg,hb,hj⟩ := k
  refine ⟨g*f,C.isometryGroup.mul_mem hg hf,fun he ↦
    (det_comp g.toLinearMap f.toLinearMap).trans ?_,fun x ↦ ?_⟩
  · rw [ha he,hb he,mul_one]
  · change U (g (f x)) = g (f (T x))
    rw [hj,hi]

theorem SpecialOrbit.symm (h : SpecialOrbit C T S) : SpecialOrbit C S T := by
  obtain ⟨f,hf,ha,hi⟩ := h
  refine ⟨f⁻¹,C.isometryGroup.inv_mem hf,fun he ↦ ?_,fun x ↦ ?_⟩
  · have hl : f.symm.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id := by ext; simp
    have h' := congrArg LinearMap.det hl
    rw [det_comp,ha he,mul_one,det_id] at h'
    exact h'
  · change T (f.symm x) = f.symm (S x)
    apply f.injective
    rw [← hi,f.apply_symm_apply,f.apply_symm_apply]

theorem SpecialOrbit.ranks (h : SpecialOrbit C T S) (i : ℕ) : powerRank T i = powerRank S i := by
  obtain ⟨_,_,_,hi⟩ := h
  exact Jordan.ranks_of_similar hi i

namespace Levi

/-- The specified special orbit meets the nonempty set A densely. -/
def DenseOrbit (C : ClassicalSpace V) (T : Module.End ℂ V) (A : Set (Module.End ℂ V)) :=
  A.Nonempty ∧ DenseIn A {S | S ∈ A ∧ SpecialOrbit C T S}

def GeometricAt (C : ClassicalSpace V) (T : Module.End ℂ V)
    (xs bs : DualPart) (P : Submodule ℂ V) :=
  DenseOrbit C T (locus C P xs bs)

variable [FiniteDimensional ℂ V]

/-- Test density on any nonempty union of affine fibres. -/
theorem geometric_iff (hx : xs.SortedGE) (hb : bs.SortedGE)
    (ha : A ⊆ locus C P xs bs) (hn : A.Nonempty) (hf : ∀ S ∈ A, fibre C P S ⊆ A)
    (hm : MaximalAt C U xs bs P)
    (hu : ∀ X Y, MaximalAt C X xs bs P → MaximalAt C Y xs bs P → SpecialOrbit C X Y) :
    DenseOrbit C T A ↔ InducedAt C T xs bs P := by
  constructor
  · rintro ⟨_,hd⟩
    obtain ⟨X,hX⟩ := hn
    obtain ⟨Y,hY,hc⟩ := hm.fixed (ha hX)
    have hy := hf _ hX (show Y ∈ fibre C P X from ⟨hY.1,hc⟩)
    have hk : IsNilpotent U := ⟨_,hm.2.1.kill hm.1 hx hb⟩
    let : TopologicalSpace (Module.End ℂ V) := topology _
    obtain ⟨Z,hr,hz,ho⟩ := mem_closure_iff.mp (hd.2 hy) _ (ranks_open hk)
      (hY.2.2 _ hm.1 hm.2.1)
    exact ⟨Z,ho,(hm.ranks (ha hz)).mpr hr⟩
  rintro ⟨X,ho,hX⟩
  refine ⟨hn,fun _ h ↦ h.1,?_⟩
  apply Set.Subset.trans (hm.open_dense hx hb ha hf).2.2
  let : TopologicalSpace (Module.End ℂ V) := topology _
  exact closure_mono fun Y hy ↦ ⟨hy.1,ho.trans (hu X Y hX hy.2)⟩

theorem InducedAt.open_in (h : InducedAt C T xs bs P) (hx : xs.SortedGE) (hb : bs.SortedGE)
    (ha : A ⊆ locus C P xs bs)
    (hu : ∀ X Y, MaximalAt C X xs bs P → MaximalAt C Y xs bs P → SpecialOrbit C X Y) :
    OpenIn A {S | S ∈ A ∧ SpecialOrbit C T S} := by
  obtain ⟨X,hx',hm⟩ := h
  refine ⟨_,ranks_open (T := X) ⟨_,hm.2.1.kill hm.1 hx hb⟩,?_⟩
  ext S
  apply and_congr_right
  intro hs
  exact ⟨fun h ↦ fun i ↦ (hx'.symm.trans h).ranks i |>.le,
    fun hr ↦ hx'.trans (hu X S hm ((hm.ranks (ha hs)).mpr hr))⟩

end Levi
end BMSZ.Orbit
