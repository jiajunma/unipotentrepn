import CombUnipotent.Theory.MixedBoundGrowthRank

/-! # Growth inequality for a proper prime quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Module Submodule

variable {R : Type} [Ring R] [Algebra ℂ R] {I J : TwoSidedIdeal R}
  {V W : Submodule ℂ R} {n d : ℕ}


def multiply (I : TwoSidedIdeal R) (x : R) : Module.End ℂ (R ⧸ space I) :=
  (space I).mapQ (space I) (LinearMap.mulRight ℂ x) (fun y hy ↦ I.mul_mem_right y x hy)

theorem multiply_mk (I : TwoSidedIdeal R) (x y : R) :
    multiply I x ((space I).mkQ y) = (space I).mkQ (y*x) := rfl

theorem injective {x : R} (h : ∀ r, r*x ∈ I → r ∈ I) :
    Function.Injective (multiply I x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨y,rfl⟩ := (space I).mkQ_surjective z
  rw [multiply_mk,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
  exact h y

theorem increment (h : I ≤ J) {x : R} (hx : x ∈ J) (hr : ∀ r, r*x ∈ I → r ∈ I)
    (hv : V.FG) (hxv : x ∈ V) (n : ℕ) :
    size I V n + size J V (n+1) ≤ size I V (n+1) := by
  have := finite I hv (n+1)
  rw [size,size,← factor_map h]
  refine size_inequality _ _ _ _ (injective hr) ?_ ?_
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [multiply_mk]
    exact ⟨y*x,by rw [pow_succ]; exact Submodule.mul_mem_mul hy hxv,rfl⟩
  intro z
  obtain ⟨y,rfl⟩ := (space I).mkQ_surjective z
  change (space J).mkQ (y*x) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (J.mul_mem_left _ _ hx)

end BMSZ.Theory.MixedBound
