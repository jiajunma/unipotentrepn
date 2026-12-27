import CombUnipotent.Analysis.IntegralComparePiece

/-! # Equivariant exactness of the opposite quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}
variable (ha : F.act = G.act) (k : ℤ)

theorem opposite_onto : Function.Surjective (opposite ha k) := by
  intro y
  obtain ⟨y,rfl⟩ := (prior ha.symm (-k)).mkQ_surjective y
  obtain ⟨x,hx⟩ := (mem_compare ha.symm).mp y.prop
  have hr : F.Related G k x y.val := related_swap.mpr hx
  exact ⟨⟨x,(mem_compare ha).mpr ⟨y.val,hr⟩⟩,opposite_eq ha k _ _ hr⟩

theorem opposite_kernel (x : F.compare G ha k) :
    opposite ha k x = 0 ↔ x.val ∈ F.compare G ha (k-1) := by
  rw [← related_kernel ha]
  constructor
  · intro hx
    have hp := (Submodule.Quotient.mk_eq_zero _).mp hx
    have hr : F.Related G k 0 (partner ha k x).val := (related_cokernel ha).mpr hp
    simpa only [sub_zero,sub_self] using (partner_related ha k x).sub hr
  · intro hr
    exact (opposite_eq ha k x 0 hr).trans (map_zero _)

theorem opposite_exact :
    (Submodule.inclusion (compare_le ha k)).range = (opposite ha k).ker := by
  ext x
  rw [LinearMap.mem_ker,opposite_kernel]
  constructor
  · rintro ⟨y,rfl⟩
    exact y.prop
  · intro hx
    exact ⟨⟨x.val,hx⟩,rfl⟩

variable {H K D : Type*} [Group H] [Group K] [Fintype D] [TopologicalSpace X]
  {P : Paths V H D} {i : K →* H} {t : H → X →L[ℂ] X}

theorem opposite_compact (hF : Good P i t F) (hG : Good P i t G)
    (u : K) (x : F.compare G ha k) :
    opposite ha k ((compare_stable ha hF hG k).restrict u x) =
      ((compare_stable ha.symm hG hF (-k)).between
        (compare_stable ha.symm hG hF (-k-1))).modulo u (opposite ha k x) :=
  opposite_eq ha k _ ((compare_stable ha.symm hG hF (-k)).restrict u (partner ha k x))
    ((partner_related ha k x).compact hF hG u)

end BMSZ.Analysis.SectionTen.Moment.Layers
