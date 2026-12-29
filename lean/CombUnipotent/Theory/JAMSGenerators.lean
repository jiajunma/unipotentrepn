import CombUnipotent.Theory.JAMSCharacter
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # The generating set in the three matrix enveloping algebras -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family

open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Pass generation of the tensor algebra through its defining quotient.
This keeps the matrix calculation independent of the associated-graded models. -/
theorem generators (f : Family) (n : ℕ) :
    Algebra.adjoin ℂ (Set.range (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n)) = ⊤ := by
  let q := mkAlgHom ℂ (f.Lie n)
  have hs : Function.Surjective q := RingCon.mkₐ_surjective (ringCon ℂ (f.Lie n))
  have h := q.map_adjoin (Set.range (TensorAlgebra.ι ℂ (M := f.Lie n)))
  rw [TensorAlgebra.adjoin_range_ι, Algebra.map_top, (AlgHom.range_eq_top q).mpr hs,
    ← Set.range_comp] at h
  exact h.symm

/-- Commuting with the generators suffices, including in dimension zero. -/
theorem central_generator {f : Family} {n : ℕ} (x : f.Lie n)
    (h : ∀ y : f.Lie n, ⁅y, x⁆ = 0) :
    ι ℂ x ∈ Subalgebra.center ℂ (f.U n) := by
  have hx : ι ℂ x ∈ Subalgebra.centralizer ℂ
      (Set.range (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n)) := by
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨y, rfl⟩
    apply sub_eq_zero.mp
    rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, h, map_zero]
  have ht := Algebra.adjoin_le_centralizer_centralizer ℂ
    (Set.range (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n))
  rw [generators] at ht
  exact Subalgebra.mem_center_iff.mpr fun u ↦
    ((Subalgebra.mem_centralizer_iff ℂ).mp (ht (show u ∈ ⊤ from trivial)) _ hx).symm

end BMSZ.Theory.Paper.JAMS.Family
