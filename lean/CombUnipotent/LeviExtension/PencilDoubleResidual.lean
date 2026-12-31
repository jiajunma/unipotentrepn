import CombUnipotent.LeviExtension.PencilDoubleProjection
import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # The three residual columns have the required heights -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T : Module.End ℂ V}

/-- The three residual columns have the required heights. -/
theorem pencil_double_residual (h : Good s xs n)
    (hp : Partition (orthogonal s) xs)
    (hc : HasColumns T (doubledOrbit s xs n))
    (hlt : kappa s xs.sum n < first (momentDescent xs n)) :
    column T 0 = kappa s xs.sum n + 1 ∧
      column T 1 = kappa s xs.sum n ∧ column T 2 = kappa s xs.sum n := by
  obtain ⟨ho, hu⟩ := pencil_double_projection h hp hlt
  have h0 : (doubledOrbit s xs n).getD 0 0 = kappa s xs.sum n + 1 := by
    simp [doubledOrbit, induce, induceComplex, Triple.cols, collapsed,
      exceptional, ho, hu]
  have h1 : (doubledOrbit s xs n).getD 1 0 = kappa s xs.sum n := by
    simp [doubledOrbit, induce, induceComplex, Triple.cols, collapsed,
      exceptional, ho, hu]
  have h2 : (doubledOrbit s xs n).getD 2 0 = kappa s xs.sum n := by
    simp [doubledOrbit, induce, induceComplex, Triple.cols, collapsed,
      exceptional, ho, hu]
  exact ⟨(hc.height 0).symm.trans h0,
    (hc.height 1).symm.trans h1,
    (hc.height 2).symm.trans h2⟩

end BMSZ.Theory.LeviExtension.Effective
