import CombUnipotent.Analysis.IntegralFockHalfTrace

/-! # Logarithmic derivative of the annihilation determinant -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
open Module Symplectic OrthogonalSum Heisenberg Quantization
open Complex (I)

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {C : ClassicalSpace E}

def logBlock (g : C.realGroup) (X : End ℂ E) : End ℂ E :=
  minus C * g.val.toLinearMap * X * minus C * (equiv g).symm.toLinearMap

theorem logBlock_apply (g : C.realGroup) (X : End ℂ E) (x : E) :
    logBlock g X (block g x) = minus C (g.val (X (minus C x))) := by
  change minus C (g.val (X (minus C ((equiv g).symm (equiv g x))))) = _
  rw [(equiv g).symm_apply_apply]

theorem logBlock_trace (g : C.realGroup) (X : End ℂ E) :
    LinearMap.trace ℂ E (logBlock g X) = LinearMap.trace ℂ E (read g * X) := by
  have h : minus C * read g = read g := by
    ext x
    exact minus_fixed C (read_minus g x)
  rw [logBlock,LinearMap.trace_mul_comm]
  change LinearMap.trace ℂ E (read g * X * minus C) = _
  rw [LinearMap.trace_mul_comm,← mul_assoc,h]

theorem jacobi (f : ℝ → C.realGroup) (t : ℝ) (X : End ℂ E)
    (h : ∀ x (φ : Module.Dual ℂ E),
      HasDerivAt (fun u ↦ φ ((f u).val x)) (φ ((f t).val (X x))) t) :
    HasDerivAt (fun u ↦ LinearMap.det (block (f u)))
      (LinearMap.trace ℂ E (read (f t) * X) * LinearMap.det (block (f t))) t := by
  let b := base E
  let M (u) := LinearMap.toMatrix b b (block (f u))
  let A := LinearMap.toMatrix b b (logBlock (f t) X)
  have hn : (M t).det ≠ 0 := by rw [LinearMap.det_toMatrix]; exact det_ne_zero _
  have ht (i j) : HasDerivAt (fun u ↦ M u i j) ((A * M t) i j) t := by
    unfold M A
    rw [← LinearMap.toMatrix_mul,LinearMap.toMatrix_apply,mul_apply_eq_comp,logBlock_apply]
    simp only [LinearMap.toMatrix_apply,block_apply,map_add,add_apply]
    exact (h (minus C (b j)) ((b.coord i).comp (minus C))).const_add _
  have ha := Two.Fock.jacobi hn ht
  simpa only [A,M,← LinearMap.trace_eq_matrix_trace,LinearMap.det_toMatrix,
    logBlock_trace] using ha

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
