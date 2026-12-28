import CombUnipotent.Theory.MixedBoundGrowthSteps

/-! # Rank-nullity with an injected subspace in the kernel -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Module Submodule

variable {R : Type} [Ring R] [Algebra ℂ R] {I J : TwoSidedIdeal R}
  {V W : Submodule ℂ R} {n d : ℕ}


theorem size_inequality {E F : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (A B : Submodule ℂ E) [FiniteDimensional ℂ B]
    (f : E →ₗ[ℂ] E) (q : E →ₗ[ℂ] F) (hi : Function.Injective f)
    (hu : A.map f ≤ B) (hk : ∀ x, q (f x) = 0) :
    finrank ℂ A + finrank ℂ (B.map q) ≤ finrank ℂ B := by
  let t := q.comp B.subtype
  have e : t.range = B.map q := by
    unfold t
    rw [LinearMap.range_comp,B.range_subtype]
  have ha : A.map f ≤ t.ker.map B.subtype := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨_,hu (Submodule.mem_map_of_mem hx)⟩,hk _,rfl⟩
  have g : t.ker.map B.subtype ≤ B := by
    rintro _ ⟨x,_,rfl⟩
    exact x.prop
  have : FiniteDimensional ℂ (t.ker.map B.subtype) :=
    Module.Finite.of_injective (Submodule.inclusion g) (Submodule.inclusion_injective g)
  have h := Submodule.finrank_mono ha
  rw [Submodule.finrank_map_subtype_eq,← (A.equivMapOfInjective f hi).finrank_eq] at h
  rw [← e,add_comm,← t.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left h _

end BMSZ.Theory.MixedBound
