import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # The nonexceptional gap pattern at position zero gives the two equal columns -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T : Module.End ℂ V}

/-- The nonexceptional gap pattern at position zero gives the two equal columns. -/
theorem pencil_double_rank (h : Good s xs n) (hp : Partition (orthogonal s) xs) (hn : 2 ≤ xs.sum)
    (hc : HasColumns T (doubledOrbit s xs n))
    (ho : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) = false)
    (hle : first (momentDescent xs n) ≤ kappa s xs.sum n) :
    column T 0 = kappa s xs.sum n ∧ column T 1 = kappa s xs.sum n := by
  have htop := top_position (h.descent hp).sorted (h.kappa_pos hp.sorted hn)
    (h.kappa_ge hp.sorted)
  rw [if_pos hle] at htop
  have hgap := gap_pattern (T := T) (o := orthogonal s.dual)
    (xs := momentDescent xs n) (k := kappa s xs.sum n)
    (h.descent hp) (h.kappa_pos hp.sorted hn) (h.kappa_ge hp.sorted) hc
  dsimp only at hgap
  rw [htop, ho] at hgap
  simpa using hgap

end BMSZ.Theory.LeviExtension.Effective
