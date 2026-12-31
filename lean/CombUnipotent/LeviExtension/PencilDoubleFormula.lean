import CombUnipotent.LeviExtension.PencilDoubleDimension
import CombUnipotent.LeviExtension.PencilDoubleRank
import CombUnipotent.LeviExtension.PencilDoubleResidual
import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # Combine the gap pattern with the Cayley path difference -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T : Module.End ℂ V}

/-- Combine the gap pattern with the Cayley path difference. -/
theorem pencil_double_formula (h : Good s xs n) (hp : Partition (orthogonal s) xs) (hn : 2 ≤ xs.sum) (hc : HasColumns T (doubledOrbit s xs n)) :
    (column T 1 + (if exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) then 1 else 0) = kappa s xs.sum n) ∧
      (column T 0 - column T 1 = if exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) then 2 else if first (momentDescent xs n) ≤ kappa s xs.sum n then 0 else 1) := by
  classical
  cases hE : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) with
  | false =>
      have ho : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) = false := hE
      constructor
      · by_cases hle : first (momentDescent xs n) ≤ kappa s xs.sum n
        · have hr := pencil_double_rank h hp hn hc ho hle
          simpa [ho] using hr.2
        · have hlt : kappa s xs.sum n < first (momentDescent xs n) := by omega
          have hres := pencil_double_residual h hp hc hlt
          simpa [ho] using hres.2.1
      · by_cases hle : first (momentDescent xs n) ≤ kappa s xs.sum n
        · have hr := pencil_double_rank h hp hn hc ho hle
          have h0 := hr.1
          have h1 := hr.2
          have hsub : column T 0 - column T 1 = 0 := by omega
          simpa [ho, hle] using hsub
        · have hlt : kappa s xs.sum n < first (momentDescent xs n) := by omega
          have hres := pencil_double_residual h hp hc hlt
          have h0 := hres.1
          have h1 := hres.2.1
          have hsub : column T 0 - column T 1 = 1 := by omega
          simpa [ho, hle] using hsub
  | true =>
      have he : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) = true := hE
      have hd := pencil_double_dimension h hp hn hc he
      rcases hd with ⟨h0, h1⟩
      constructor
      · simpa [he] using h1
      · have hsub : column T 0 - column T 1 = 2 := by omega
        simpa [he] using hsub

end BMSZ.Theory.LeviExtension.Effective
