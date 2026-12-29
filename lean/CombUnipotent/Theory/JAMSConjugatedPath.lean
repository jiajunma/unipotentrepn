import CombUnipotent.Theory.JAMSCoordinateTransport

/-! # Transport of the entire differential along the full matrix group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis

theorem transport_differential {f : Family} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {m m₁
    : G → Mat n} {X : Action G} {d : f.U n →ₐ[ℂ] Module.End ℂ X.V} (u : f.fullGroup n) (he : ∀ g,
    m₁ g = u.val.inv * m g * u.val.val) (hd : Differentiates m X d) :
    Differentiates m₁ X (d.comp (f.fullAction n u).toAlgHom) := by
  intro c hc
  obtain ⟨x, hmat, hweak⟩ := hd c hc
  refine ⟨onLie u⁻¹ x, ?_, ?_⟩
  · simp only [he]
    exact right_matrix_derivative
      (left_matrix_derivative (p := fun t ↦ m (c t)) (x := x.val) hmat u.val.inv)
      u.val.val
  · intro v L
    have hcomp : (d.comp (f.fullAction n u).toAlgHom) (ι ℂ (onLie u⁻¹ x)) =
        d (ι ℂ x) := by
      change d (f.fullAction n u (ι ℂ (onLie u⁻¹ x))) = d (ι ℂ x)
      rw [fullAction_inverse_generator u x]
    rw [hcomp]
    exact hweak v L

end BMSZ.Theory.Paper.JAMS.Family
