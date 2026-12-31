import CombUnipotent.LeviExtension.VectorMean

/-! # The coefficient range is finite dimensional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (x : V)

/-- The coefficient range is finite dimensional. -/
theorem window_profile_finite
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K ↦ r k x)))
    (L : Dual ℂ V →ₗ[ℂ] (K → ℂ))
    (hL : ∀ l k, L l k = l (r k x)) :
    FiniteDimensional ℂ (LinearMap.range L) := by
  let S : Submodule ℂ V := Submodule.span ℂ (Set.range fun k : K ↦ r k x)
  haveI : FiniteDimensional ℂ S := hf
  haveI : FiniteDimensional ℂ (Dual ℂ S) := by infer_instance
  let y : K → S := fun k =>
    ⟨r k x, Submodule.subset_span (Set.mem_range_self k)⟩
  let L' : Dual ℂ S →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun l k => l (y k)
      map_add' := by
        intro l₁ l₂
        funext k
        rfl
      map_smul' := by
        intro a l
        funext k
        rfl }
  have hle : LinearMap.range L ≤ LinearMap.range L' := by
    rintro z hz
    simp only [LinearMap.mem_range] at hz
    rcases hz with ⟨l, hl⟩
    subst z
    refine ⟨l.comp S.subtype, ?_⟩
    funext k
    rw [hL]
    rfl
  haveI : FiniteDimensional ℂ (LinearMap.range L') := by
    apply FiniteDimensional.of_surjective L'.rangeRestrict
    intro z
    have hz := z.property
    simp only [LinearMap.mem_range] at hz
    obtain ⟨l, hl⟩ := hz
    refine ⟨l, ?_⟩
    apply Subtype.ext
    exact hl
  exact Submodule.finiteDimensional_of_le hle

end BMSZ.Theory.LeviExtension.CompactBase
