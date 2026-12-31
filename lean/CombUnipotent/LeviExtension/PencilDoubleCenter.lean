import CombUnipotent.LeviExtension.PencilDoubleSeparation
import CombUnipotent.LeviExtension.PencilShortModel
import CombUnipotent.LeviExtension.PencilShortTangent
import CombUnipotent.LeviExtension.PencilShortLeft
import CombUnipotent.LeviExtension.PencilShortRight
import CombUnipotent.LeviExtension.PencilPlaneSign

/-! # Exceptional separation transfers to the original columns -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Eigenflag Levi SYD BMSZ.Analysis ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {s : Kind} {k : ℕ} {E : SYD} {D : ILS} {xs : DualPart} {n : ℕ}

/-- Exceptional separation transfers to the original columns. -/
theorem pencil_double_center (h : Good s xs n) (hp : Partition (orthogonal s) xs) (hn : 2 ≤ xs.sum) (hy : Permitted s.dual (kappa s xs.sum n) E) (hc : first (cols E) = first (momentDescent xs n)) (he : exceptional (orthogonal s.dual) (kappa s xs.sum n) (cols E) = true) : orthogonal s.dual = true ∧ position (cols E) (kappa s xs.sum n) = 0 := by
  have he_desc : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) = true := by
    unfold exceptional at he ⊢
    rw [hc] at he
    exact he
  have hsep := pencil_double_separation h hp hn he_desc
  have hsep2 := hsep.2
  rw [top_position (h.descent hp).sorted (h.kappa_pos hp.sorted hn) (h.kappa_ge hp.sorted)] at hsep2
  refine ⟨hsep.1, ?_⟩
  rw [top_position hy.typed.partition.sorted hy.positive (permitted_second hy), hc]
  exact hsep2

end BMSZ.Theory.LeviExtension.Effective
