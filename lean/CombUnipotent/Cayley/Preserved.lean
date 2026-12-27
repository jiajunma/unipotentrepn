import CombUnipotent.Cayley.Reflect

/-! # Extending conjugacies of either representative to the whole homomorphism -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

variable {s t : Normal C} {u v : Module.End ℂ V}
open Reflection

variable [FiniteDimensional ℂ V]

theorem match_real (h : ∀ x, t.E (u x) = u (s.E x))
    (hu : ∀ x y, C.B (u x) (u y) = C.B x y) (hj : ∀ x, C.J (u x) = u (C.J x)) :
    ∃ v, Matches s t v ∧ (∀ x y, C.B (v x) (v y) = C.B x y) ∧ j C v = v := by
  have he : delta s.basic.E t.basic.E u = 0 := delta_zero.mpr h
  obtain ⟨v,hv,hd⟩ := Frame.project he
  have hm := matches_iff.mpr hv
  refine ⟨v,hm,hv.isometry he hd hu,((matches_iff.mp hm.j_map).unique hv ?_)⟩
  have hr := j_range (s := s) (t := t) hd
  rw [map_sub,(j_fixed C u).mpr hj] at hr
  change j C v - v ∈ range (delta s.E t.E)
  simpa only [sub_sub_sub_cancel_left] using (range (delta s.E t.E)).sub_mem hd hr

theorem project_graded (h : ∀ x, t.X (u x) = u (s.X x))
    (hu : ∀ x y, C.B (u x) (u y) = C.B x y) (hl : ∀ x, C.L (u x) = u (C.L x)) :
    ∃ v, Matches s t v ∧ (∀ x y, C.B (v x) (v y) = C.B x y) ∧ l C v = v ∧
      u - v ∈ range (delta s.X t.X) := by
  have hs : s.rotated.E = s.X := s.map_X
  have ht : t.rotated.E = t.X := t.map_X
  have he : delta s.rotated.E t.rotated.E u = 0 := by rw [hs,ht]; exact delta_zero.mpr h
  obtain ⟨v,hv,hd⟩ := Frame.project he
  have hm := rotated_iff.mpr hv
  have hi := hv.isometry he hd hu
  rw [hs,ht] at hd
  refine ⟨v,hm,hi,((rotated_iff.mp hm.l_map).unique hv ?_),hd⟩
  rw [hs,ht]
  have hr := l_range hd
  rw [map_sub,(l_fixed C u).mpr hl] at hr
  simpa only [sub_sub_sub_cancel_left] using (range (delta s.X t.X)).sub_mem hd hr

theorem match_graded (h : ∀ x, t.X (u x) = u (s.X x))
    (hu : ∀ x y, C.B (u x) (u y) = C.B x y) (hl : ∀ x, C.L (u x) = u (C.L x)) :
    ∃ v, Matches s t v ∧ (∀ x y, C.B (v x) (v y) = C.B x y) ∧ l C v = v := by
  obtain ⟨v,hv,hb,hl',_⟩ := project_graded h hu hl
  exact ⟨v,hv,hb,hl'⟩

end Normal

end BMSZ.Cayley
