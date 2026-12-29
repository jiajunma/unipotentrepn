import CombUnipotent.Analysis.IntegralCycleReflectionTable

/-! # Reading a stabilizer action after projection
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Cayley.KS BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] (U : α → Subgroup G) (r : G → ι → ℂ)

theorem project_read (i : α)
    (P : (Stabilizer.bundles U r).K →+ (Stabilizer.bundles U r).K)
    (hP : ∀ A : Stabilizer.Entry U r, P ((Stabilizer.bundles U r).bundle A) =
        if A.base = i then (Stabilizer.bundles U r).bundle A else 0)
    (j : α) {X : Type} [AddCommGroup X] [Module ℂ X] (t : U j → X → X) :
  P (Stabilizer.read U r j t) = if j = i then Stabilizer.read U r j t else 0 := by
  unfold Stabilizer.read
  split
  · next h =>
      have := h.choose_spec.1
      exact hP (Stabilizer.entry h.choose_spec.2.1)
  · simp

end BMSZ.AC.Rees
