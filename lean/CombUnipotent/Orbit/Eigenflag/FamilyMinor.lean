import CombUnipotent.Orbit.Eigenflag.PolynomialSection

/-! # A rank certificate on a polynomial family of subspaces -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

open Zariski
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open Filter
variable {f : ℂ → W →ₗ[ℂ] V}

omit [FiniteDimensional ℂ V] in
/-- A nonvanishing minor at the origin controls a polynomial
family away from at most finitely many parameters. -/
theorem family_minor (hf : polynomial_family f) :
    ∃ d ∈ functions ℂ, d 0 = 1 ∧
      ∀ s, d s ≠ 0 → finrank ℂ (range (f 0)) ≤ finrank ℂ (range (f s)) := by
  let U := range (f 0)
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.subtype_injective)
  obtain ⟨q,hq⟩ := (f 0).rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (fun y ↦ by obtain ⟨x,hx⟩ := y.prop; exact ⟨x,Subtype.ext hx⟩))
  refine ⟨_,det_regular (fun s ↦ p ∘ₗ f s ∘ₗ q) (fun w l ↦ hf (q w) (l ∘ₗ p)),?_,?_⟩
  · have he : f 0 ∘ₗ q = U.subtype := by
      change (U.subtype ∘ₗ (f 0).rangeRestrict) ∘ₗ q = _
      rw [comp_assoc,hq,comp_id]
    rw [he,hp,det_id]
  · intro s hs
    have hi : Function.Injective (f s ∘ₗ q) := fun _ _ h ↦
      (LinearMap.equivOfDetNeZero _ hs).injective (congrArg p h)
    change finrank ℂ U ≤ _
    rw [← finrank_range_of_inj hi]
    exact Submodule.finrank_mono (range_comp_le_range _ _)

omit [FiniteDimensional ℂ V] in
theorem generic_rank (hf : polynomial_family f) :
    ∀ᶠ s in cofinite, finrank ℂ (range (f 0)) ≤ finrank ℂ (range (f s)) := by
  obtain ⟨d,hd,h₀,h⟩ := family_minor hf
  have hn : {s | d s = 0}.Finite := by
    simpa using line_finite (x := 0) (v := 1) (z := 0) hd (by simp [h₀])
  exact (show ∀ᶠ s in cofinite, d s ≠ 0 from
    eventually_cofinite.mpr (by simpa using hn)).mono h

end BMSZ.Orbit.Eigenflag
