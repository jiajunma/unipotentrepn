import CombUnipotent.Theory.JAMSAction
import CombUnipotent.Theory.JAMSAdjointImage
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Constant matrix factors in path derivatives and the image of stable ideals -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem left_matrix_derivative {n : ℕ} {p : ℝ → Mat n} {x : Mat n} (hp : ∀ i j, HasDerivAt (fun t ↦
    p t i j) (x i j) 0) (a : Mat n)  :
    ∀ i j, HasDerivAt (fun t ↦ (a * p t) i j) ((a * x) i j) 0 := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k t ↦ a i k * p t k j)
    (A' := fun k ↦ a i k * x k j)
    (fun k _ ↦ HasDerivAt.const_mul (a i k) (hp k j))

theorem right_matrix_derivative {n : ℕ} {p : ℝ → Mat n} {x : Mat n} (hp : ∀ i j, HasDerivAt (fun t
    ↦ p t i j) (x i j) 0) (a : Mat n)  :
    ∀ i j, HasDerivAt (fun t ↦ (p t * a) i j) ((x * a) i j) 0 := by
  intro i j
  simp only [Matrix.mul_apply]
  apply HasDerivAt.fun_sum (A := fun k t ↦ p t i k * a k j)
    (A' := fun k ↦ x i k * a k j) (u := Finset.univ)
  intro k hk
  exact (hp i k).mul_const (a k j)

theorem fullAction_inverse_generator {f : Family} {n : ℕ} (g : f.fullGroup n) (x : f.Lie n) :
    f.fullAction n g (ι ℂ (onLie g⁻¹ x)) = ι ℂ x := by
  rw [fullAction_gen, ← onLie_mul, mul_inv_cancel]
  have h : onLie (1 : f.fullGroup n) x = x := by
    apply Subtype.ext
    change (1 : Mat n) * x.val * 1 = x.val
    simp
  rw [h]

theorem killed_precompose {f : Family} {n : ℕ} (g : f.fullGroup n) {V : Type} [AddCommGroup V]
    [Module ℂ V] {l : List ℤ} {d : f.U n →ₐ[ℂ] Module.End ℂ V} (h : Killed l d) :
    Killed l (d.comp (f.fullAction n g).toAlgHom) := by
  rcases h with ⟨I, hI, hann⟩
  refine ⟨I, hI, ?_⟩
  intro a ha v
  change d (f.fullAction n g a) v = 0
  exact hann _ (hI.1.2.2 (f.fullAction n g) (fullAction_adjoint g) a ha) v

end BMSZ.Theory.Paper.JAMS.Family
