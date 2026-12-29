import CombUnipotent.Annihilator.TraceCommutation

/-! # Central elements from the traces of powers in any finite representation -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}
namespace Arrays
open LieAlgebra
variable (K : D.InvariantForm) (e : Basis (Fin n) ℂ M.V)

theorem central_of_generators {z : D.U} (h : ∀ x, D.gen x * z = z * D.gen x) :
    z ∈ Subalgebra.center ℂ D.U := by
  apply Subalgebra.mem_center_iff.mpr
  intro y
  have hy : y ∈ Algebra.adjoin ℂ (Set.range D.gen) := by
    rw [show Algebra.adjoin ℂ (Set.range D.gen) = ⊤ from enveloping_generated D.L]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem u hu => obtain ⟨x,rfl⟩ := hu; exact h x
  | algebraMap c => exact Algebra.commutes c z
  | add u v _ _ hu hv => rw [add_mul,mul_add,hu,hv]
  | mul u v _ _ hu hv => rw [mul_assoc,hv,← mul_assoc,hu,mul_assoc]

theorem trace_central (d : ℕ) :
    Matrix.trace (universalMatrix K e ^ d) ∈ Subalgebra.center ℂ D.U := by
  apply central_of_generators
  intro x
  apply trace_generator e x
  exact (universal_commutes K e x).pow_right d

def traceElement (d : ℕ) : Subalgebra.center ℂ D.U :=
  ⟨_,trace_central K e d⟩

end Arrays
end BMSZ.Counting.Continuation.AV
