import CombUnipotent.AC.Filtration
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Scalar polynomial action on a fixed degree obstruction
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

theorem obstruction_scalars (F : Layers V X) (n : ℕ) (p : Poly V) :
  ∃ c : ℂ, ∀ x : F.Gr, F.obstruction n (p • x) = c • F.obstruction n x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c, fun x => ?_⟩
    rw [Layers.smul_eq, Symbol.scalar]
    change F.obstruction n (c • x) = c • F.obstruction n x
    exact map_smul _ _ _
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, fun x => ?_⟩
    rw [add_smul, map_add, ha x, hb x, add_smul]
  | mul_X p a _ =>
    refine ⟨0, fun x => ?_⟩
    rw [mul_comm, mul_smul, F.obstruction_X, zero_smul]

end BMSZ.AC.Rees
