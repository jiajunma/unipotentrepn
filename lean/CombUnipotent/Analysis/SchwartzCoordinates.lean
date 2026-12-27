import CombUnipotent.Analysis.SchwartzKernel
import CombUnipotent.Analysis.TensorCongr
import CombUnipotent.Analysis.HeisenbergFourier
import CombUnipotent.Analysis.QuotientDualOscillator

/-! # The smooth tensor product in any orthogonal Schrödinger frame -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open BMSZ.Analysis.Heisenberg.Fourier
open scoped InnerProductSpace
variable {l m n : ℕ}

def gaussian (n : ℕ) := lift n (Vacuum.vector n)

theorem gaussian_unit (n : ℕ) : (∫ x, gaussian n x * gaussian n x) = 1 := by
  have he : ∀ x : Coord n, star (Vacuum.vector n x) = Vacuum.vector n x := by
    intro x
    rw [Vacuum.vector_apply,← starRingEnd_apply,Complex.conj_ofReal]
  have hu := unit n
  unfold pairing at hu
  simp_rw [he] at hu
  exact (change_measure (fun x ↦ Vacuum.vector n x * Vacuum.vector n x)).trans hu

abbrev Orth (l m n : ℕ) := E n ≃ₗᵢ[ℝ] SumSpace (E l) (E m)

theorem dimension (l m : ℕ) :
    Module.finrank ℝ (SumSpace (E l) (E m)) = l + m := by
  rw [(WithLp.linearEquiv 2 ℝ (E l × E m)).finrank_eq,Module.finrank_prod]
  simp [E]

def standard (hn : n = l + m) : Orth l m n :=
  ((stdOrthonormalBasis ℝ (SumSpace (E l) (E m))).reindex
    (finCongr ((dimension l m).trans hn.symm))).repr.symm

theorem count (A : Orth l m n) : n = l + m := by
  rw [← dimension,← A.toLinearEquiv.finrank_eq]
  simp [E]

def coordinates (A : Orth l m n) : Coord n ≃L[ℝ] Coord l × Coord m :=
  ((forget n).symm.trans A.toContinuousLinearEquiv).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (E l) (E m)).trans
      ((forget l).prodCongr (forget m)))

def pull (A : Orth l m n) : 𝓢(SumSpace (E l) (E m),ℂ) ≃L[ℂ] Model n :=
  let R := (forget n).symm.trans A.toContinuousLinearEquiv
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm)
    (by ext u x; change u (R.symm (R x)) = u x; rw [R.symm_apply_apply])
    (by ext u x; change u (R (R.symm x)) = u x; rw [R.apply_symm_apply])

def identify (A : Orth l m n) : TensorIdentification.Product l m ≃L[ℂ] Model n :=
  ((CompletedTensor.congr (lift l) (lift m)).trans
    (kernelEquiv (gaussian l) (gaussian m) (gaussian_unit l) (gaussian_unit m))).trans (pull A)

theorem identify_apply (A : Orth l m n) (f : Model l) (g : Model m) (x : Coord n) :
    identify A (pureTensor f g) x = f (coordinates A x).1 * g (coordinates A x).2 := by
  rw [identify,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,
    CompletedTensor.congr_pure]
  exact box_apply (lift l f) (lift m g) (A ((forget n).symm x))

theorem dot_inner (u v : E n) : dot (forget n u) (forget n v) = ⟪u,v⟫_ℝ := by
  rw [PiLp.inner_apply]
  change dot (forget n u) (forget n v) = ∑ i, ⟪(forget n u) i,(forget n v) i⟫_ℝ
  simp [dot,mul_comm]

theorem dot_split (A : Orth l m n) (x y : Coord n) :
    dot x y = dot (coordinates A x).1 (coordinates A y).1 +
      dot (coordinates A x).2 (coordinates A y).2 := by
  obtain ⟨u,rfl⟩ := (forget n).surjective x
  obtain ⟨v,rfl⟩ := (forget n).surjective y
  rw [dot_inner,← A.inner_map_map,WithLp.prod_inner_apply,← dot_inner,← dot_inner]
  simp [coordinates]

end BMSZ.Analysis.Heisenberg.Kernel
