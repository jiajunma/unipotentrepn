import CombUnipotent.Theory.JAMSDirections
import CombUnipotent.Theory.JAMSQuadratic
import CombUnipotent.Theory.JAMSWeakFlow

/-! # The weak flow of a specified matrix tangent on the given action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis InducedUnitary Quadratic

variable {G : Type} [Group G] {n : ℕ}

/-- Apply the given enveloping algebra homomorphism to a matrix generator. -/
def matrixAction (X : Action G) (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V) :
    Mat n →ₗ[ℂ] Module.End ℂ X.V :=
  (Family.linearGenerator X d).comp (matrixLie n)

theorem matrix_flow [TopologicalSpace G] {X : Action G} {m : G → Mat n}
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d)
    (c : ℝ → G) (hc : OpenCell.Compact.Direction c) (Y : Mat n)
    (hY : ∀ i j, HasDerivAt (fun t ↦ m (c t) i j) (Y i j) 0) :
    WeakFlow (fun t ↦ operators X (c t)) (matrixAction X d Y) := by
  obtain ⟨x, hx, h⟩ := hd c hc
  have he : x = matrixLie n Y := by
    apply Subtype.ext
    exact Matrix.ext fun i j ↦ (hx i j).unique (hY i j)
  subst x
  refine ⟨?_, ?_, h⟩
  · intro v
    change operators X (c 0) v = v
    rw [hc.zero, map_one]
    rfl
  · intro s t v
    change operators X (c (s + t)) v = operators X (c s) (operators X (c t) v)
    rw [hc.add, map_mul]
    rfl

/-- Compare the weak derivatives after moving a group element to the
continuous dual and after conjugating the path. -/
theorem conjugate_flow (X : Action G) [SeparatingDual ℂ X.V] (c : ℝ → G)
    (g : G) {Y Z : Module.End ℂ X.V}
    (hc : WeakFlow (fun t ↦ operators X (c t)) Y)
    (hg : WeakFlow (fun t ↦ operators X (g * c t * g⁻¹)) Z) (v : X.V) :
    X.act g (Y v) = Z (X.act g v) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have h := hg.2.2 (X.act g v) L
  have e : (fun t ↦ L (operators X (g * c t * g⁻¹) (X.act g v))) =
      fun t ↦ L.comp (operators X g) (operators X (c t) v) := by
    funext t
    change L (X.act (g * c t * g⁻¹) (X.act g v)) = L (X.act g (X.act (c t) v))
    change L ((X.act (g * c t * g⁻¹) * X.act g) v) = L ((X.act g * X.act (c t)) v)
    rw [← map_mul, inv_mul_cancel_right, map_mul]
  rw [e] at h
  exact (hc.2.2 v (L.comp (operators X g))).unique h

theorem conjugate_direction [TopologicalSpace G] [IsTopologicalGroup G]
    {c : ℝ → G} (hc : OpenCell.Compact.Direction c) (g : G) :
    OpenCell.Compact.Direction (fun t ↦ g * c t * g⁻¹) := by
  refine ⟨(continuous_const.mul hc.cont).mul continuous_const, ?_, ?_⟩
  · rw [hc.zero, mul_one, mul_inv_cancel]
  · intro s t
    rw [hc.add]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem inverse_direction [TopologicalSpace G] {c : ℝ → G}
    (hc : OpenCell.Compact.Direction c) (t : ℝ) : (c t)⁻¹ = c (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← hc.add, add_neg_cancel, hc.zero]

end BMSZ.Theory.Paper.JAMS.RankTwo
