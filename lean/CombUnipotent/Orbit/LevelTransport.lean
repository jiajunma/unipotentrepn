import CombUnipotent.Orbit.ParabolicDiagonal
import CombUnipotent.Orbit.OpenOrbit

/-!
# Moving a conjugating isometry back to the prescribed flag

In either exceptional case the level admits just two null hyperplanes.
A real element of the centralizer exchanges them. This turns an ambient
conjugacy into one preserving the flag, including at multiplicity two.
-/

noncomputable section
namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {C : ClassicalSpace V} {X Y : Module.End ℂ V} {E : Submodule ℂ V}
    {e : V ≃ₗ[ℂ] V} {i : ℕ}

theorem Conjugate.level_mem (h : Conjugate C C X Y e)
    {x : V} (hx : x ∈ level X i) : e x ∈ level Y i := by
  refine ⟨mem_ker.mpr (by rw [h.act,mem_ker.mp hx.1,map_zero]),?_⟩
  obtain ⟨w,hw⟩ := hx.2
  exact ⟨e w,by rw [h.power,hw]⟩

theorem fixed_image (hf : e ∈ fixSpace E) : E.map e.toLinearMap = E := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hf y).mpr hy
  · intro hx
    exact ⟨e.symm x,(hf _).mp (by rwa [e.apply_symm_apply]),e.apply_symm_apply x⟩

variable [FiniteDimensional ℂ V]

theorem Conjugate.axis_exact (h : Conjugate C C X Y e) (hs : E ≤ level X i)
    (ht : E ≤ level Y i) (hd : column Y i = finrank ℂ E) :
    E.map e.toLinearMap = E := by
  apply fixed_image
  apply mem_fixSpace.mpr
  intro x hx
  rw [Submodule.eq_of_le_of_finrank_eq ht hd.symm]
  exact h.level_mem (hs hx)

namespace DoubleLevel
variable (h : DoubleLevel C Y E i)
include h

theorem correct {t : V} (ht : (Y^i) t ∈ level Y i) (hn : C.B ((Y^i) t) t ≠ 0)
    {a : V ≃ₗ[ℂ] V} (ha : a ∈ realCentralizer C Y)
    (hr : ∀ v, (Y^i) v ∈ level Y i → a ((Y^i) v) =
      (Y^i) v - (2 * C.B ((Y^i) v) t / C.B ((Y^i) t) t) • (Y^i) t)
    (he : Conjugate C C X Y e) (hs : E ≤ level X i)
    (hi : ∀ w, (X^i) w ∈ E → C.B ((X^i) w) w = 0) :
    ∃ f, Conjugate C C X Y f ∧ E.map f.toLinearMap = E := by
  have hfix : e ∈ fixSpace E ∨ e.trans a ∈ fixSpace E := by
    apply fixSpace_or
    intro x hx
    obtain ⟨w,rfl⟩ := (hs hx).2
    have hw : (Y^i) (e w) ∈ level Y i := by rw [he.power]; exact he.level_mem (hs hx)
    have hq : C.B ((Y^i) (e w)) (e w) = 0 := by rw [he.power,he.form,hi w hx]
    rw [LinearEquiv.trans_apply,← he.power,hr _ hw]
    exact h.alternatives ht hn _ hw hq
  rcases hfix with hl|hl
  · exact ⟨e,he,fixed_image hl⟩
  · have hc : Conjugate C C Y Y a := ⟨⟨rfl,rfl,ha.1.1,ha.1.2⟩,ha.2⟩
    exact ⟨_,he.trans hc,fixed_image hl⟩

omit h in
theorem align_zero (h₀ : DoubleLevel C Y E 0) (hε : C.ε = 1)
    (he : Conjugate C C X Y e) (hs : E ≤ level X 0)
    (hi : ∀ w, (X^0) w ∈ E → C.B ((X^0) w) w = 0) :
    ∃ f, Conjugate C C X Y f ∧ E.map f.toLinearMap = E := by
  obtain ⟨_,t,_,ht,hj,_,hn⟩ := h₀.reflecting_vector
  exact h₀.correct ht hn (line_centralizes hε h₀.skew (show Y t = 0 from ht.1) hj hn)
    (fun _ _ ↦ rfl) he hs hi

omit h in
theorem align_one (h₁ : DoubleLevel C Y E 1) (hε : C.ε = -1)
    (he : Conjugate C C X Y e) (hs : E ≤ level X 1)
    (hi : ∀ w, (X^1) w ∈ E → C.B ((X^1) w) w = 0) :
    ∃ f, Conjugate C C X Y f ∧ E.map f.toLinearMap = E := by
  obtain ⟨_,t,_,ht,hj,_,hn⟩ := h₁.reflecting_vector
  have h₀ : Y (Y t) = 0 := by rw [pow_one] at ht; exact ht.1
  have hn' : C.B (Y t) t ≠ 0 := by rwa [pow_one] at hn
  refine h₁.correct ht hn (plane_centralizes hε h₁.skew h₁.real h₀ hj hn') ?_ he hs hi
  intro v _
  have hz := h₁.skew v (Y t)
  rw [h₀,map_zero,add_zero] at hz
  rw [pow_one]
  change planeReflection C (Y t) t (Y v) = _
  rw [planeReflection_apply,hz,mul_zero,zero_div,zero_smul,add_zero]

end DoubleLevel
end BMSZ.Orbit
