import CombUnipotent.Cayley.Average
import CombUnipotent.Cayley.Adjustment

/-! # Compact conjugacy from either one of the orbit conditions in (9.5) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

variable {s t : Normal C} {u v : Module.End ℂ V}
open Reflection
open Moment

/-- Equality of the compatible homomorphisms up to the compact group. -/
def Equivalent (s t : Normal C) : Prop :=
  ∃ f ∈ C.compactGroup, Matches s t f.toLinearMap

theorem Equivalent.real (h : Equivalent s t) :
    ∃ f ∈ C.realGroup, ∀ x, t.E (f x) = f (s.E x) := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,hf.1,delta_zero.mp (matches_iff.mp hm).e⟩

theorem Equivalent.graded (h : Equivalent s t) :
    t.X ∈ Mode.graded.orbit C s.X := by
  obtain ⟨f,hf,hm⟩ := h
  refine ⟨f,⟨hf.1.1,hf.2⟩,LinearMap.ext fun x ↦ ?_⟩
  have he (v) : t.X (f v) = f (s.X v) := by rw [← t.map_X,← s.map_X]; exact hm _ _
  rw [LinearEquiv.conj_apply_apply,← he,f.apply_symm_apply]

variable [FiniteDimensional ℂ V]

theorem compact (hm : Matches s t u) (hu : ∀ x y, C.B (u x) (u y) = C.B x y)
    (h : j C u = u ∨ l C u = u) : Equivalent s t := by
  obtain ⟨f,hf,hj,hl⟩ := average hm hu h
  obtain ⟨g,hg,hk⟩ := Polar.adjust C f hj hl
  exact ⟨g,hg.compact,fun a ↦ hk _ (s.skew a) _ (t.skew a) (hf a)⟩

theorem equivalent_real : Equivalent s t ↔ ∃ f ∈ C.realGroup, ∀ x, t.E (f x) = f (s.E x) := by
  refine ⟨Equivalent.real,?_⟩
  rintro ⟨f,hf,h⟩
  obtain ⟨v,hv,hb,hj⟩ := match_real (u := f.toLinearMap) h hf.1 hf.2
  exact compact hv hb (.inl hj)

theorem equivalent_graded : Equivalent s t ↔ t.X ∈ Mode.graded.orbit C s.X := by
  refine ⟨Equivalent.graded,?_⟩
  rintro ⟨f,hf,h⟩
  have he (x) : t.X (f x) = f (s.X x) := by
    rw [← h,LinearEquiv.conj_apply_apply,f.symm_apply_apply]
  obtain ⟨v,hv,hb,hl⟩ := match_graded (u := f.toLinearMap) he hf.1 hf.2
  exact compact hv hb (.inr hl)

theorem orbit_iff :
    t.X ∈ Mode.graded.orbit C s.X ↔ ∃ f ∈ C.realGroup, ∀ x, t.E (f x) = f (s.E x) :=
  equivalent_graded.symm.trans equivalent_real

end Normal

end BMSZ.Cayley
