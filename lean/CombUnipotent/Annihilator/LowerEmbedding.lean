import CombUnipotent.Annihilator.LowerIndependentAt

/-! # A nonzero primitive vector embeds the corresponding Verma module
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)
    {M : Fibre D.U} {v : M.V} {ν : B.Weight}

/-- There is no extra relation on a nonzero vector satisfying the
highest weight relations in a Verma module. -/
theorem embed_vector (hk : PBW.relations M v = R.relations ν)
    (hc : ∀ x, ∃ u, M.d u v = x)
    {N : Fibre D.U} {w : N.V} {μ : B.Weight}
    (hs : PBW.relations N w = R.relations μ) (ht : ∀ y, ∃ u, N.d u w = y)
    (x : M.V) (hx : x ≠ 0) (hr : R.relations μ ≤ PBW.relations M x) :
    ∃ f : N.V →ₗ[ℂ] M.V, Function.Injective f ∧ f w = x ∧
      ∀ a y, f (N.d a y) = M.d a (f y) := by
  let p := PBW.onVector N w
  let q := PBW.onVector M x
  have h : LinearMap.ker p ≤ LinearMap.ker q := fun u hu ↦ hr (hs.le hu)
  have ht' : Function.Surjective p := ht
  let f := p.liftOfSurjective ht' ⟨q,h⟩
  have he (u : D.U) : f (N.d u w) = M.d u x := by
    change (p.liftOfSurjective ht') ⟨q,h⟩ (p u) = q u
    simp
  refine ⟨f,?_,by simpa using he 1,?_⟩
  · apply LinearMap.injective_of_linearIndependent
      (le_antisymm le_top (R.lower_span (M := N) (v := w) (ν := μ) ⟨hs.ge, ht⟩))
    have eq : f ∘ R.lowerVector N w = R.lowerVector M x := funext fun s ↦ he _
    rw [eq]
    exact R.independent_at hk hc x hx
  · intro a y
    obtain ⟨b,rfl⟩ := ht y
    rw [he, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp]

end BMSZ.Counting.Continuation.AV.Flag.Roots
