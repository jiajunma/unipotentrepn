import CombUnipotent.Cayley.Multiplicities

/-! # Exact J, L and B formulas for evaluation of any two intertwiners -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}
open BMSZ.Orbit.OrthogonalFamily

namespace Model
variable (P : Model t l)

theorem real (i : Fin l) (f : Mult t i.val) (u : Std i.val) :
    C.J (f.val u) = ((P.rowSpace i).J f).val ((space i.val).J u) := by
  obtain ⟨x,rfl⟩ := (P.identify i).surjective f
  rw [P.evaluate,(P.rowIso i).real,P.evaluate,P.iso.real]
  apply congrArg P.e
  funext j
  by_cases h : j = i
  · subst j
    rw [OrthogonalFamily.j,Pi.single_eq_same,Pi.single_eq_same]
    exact pure_real x u
  rw [OrthogonalFamily.j,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem cartan (i : Fin l) (f : Mult t i.val) (u : Std i.val) :
    C.L (f.val u) = ((P.rowSpace i).L f).val ((space i.val).L u) := by
  obtain ⟨x,rfl⟩ := (P.identify i).surjective f
  rw [P.evaluate,(P.rowIso i).cartan,P.evaluate,P.iso.cartan]
  apply congrArg P.e
  funext j
  change ((Blocks.total P.A).D j).L (Pi.single i (pure i.val x u) j) = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
    exact pure_cartan x u
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem form (i : Fin l) (f g : Mult t i.val) (u v : Std i.val) :
    C.B (f.val u) (g.val v) = (P.rowSpace i).B f g * (space i.val).B u v := by
  obtain ⟨x,rfl⟩ := (P.identify i).surjective f
  obtain ⟨y,rfl⟩ := (P.identify i).surjective g
  rw [P.evaluate,P.evaluate,P.iso.form,(P.rowIso i).form,OrthogonalFamily.form,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,Pi.single_eq_same]
    exact pure_form x y u v
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,map_zero,LinearMap.zero_apply]

include P in
theorem orthogonal {i j : Fin l} (h : i ≠ j) (f : Mult t i.val) (g : Mult t j.val)
    (u : Std i.val) (v : Std j.val) : C.B (f.val u) (g.val v) = 0 := by
  obtain ⟨x,rfl⟩ := (P.identify i).surjective f
  obtain ⟨y,rfl⟩ := (P.identify j).surjective g
  rw [P.evaluate,P.evaluate,P.iso.form,OrthogonalFamily.form]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = i
  · subst k
    rw [Pi.single_eq_of_ne h,map_zero]
  rw [Pi.single_eq_of_ne hk,map_zero,LinearMap.zero_apply]

end Model

end St

end BMSZ.Cayley
