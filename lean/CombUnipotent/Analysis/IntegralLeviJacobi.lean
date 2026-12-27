import CombUnipotent.Analysis.IntegralLeviDerivative

/-! # Jacobi's formula at the identity, including dimension zero -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit
open scoped Classical Topology
open Filter

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {x p : Module.End ℂ V}
  {u v : ℂ → ℂ} {a b : ℂ} {ι : Type*}


theorem matrix_deriv [Fintype ι] [DecidableEq ι] (R : ℂ → Matrix ι ι ℂ)
    (Q : Matrix ι ι ℂ) (h₀ : R 0 = 1)
    (h : ∀ i j, HasDerivAt (fun z ↦ R z i j) (Q i j) 0) :
    UnitDerivative (fun z ↦ (R z).det) Q.trace := by
  refine ⟨by rw [h₀,Matrix.det_one],?_⟩
  let F (σ : Equiv.Perm ι) (z : ℂ) :=
    ((σ.sign:ℤ):ℂ) * ∏ i, R z (σ i) i
  have he : (fun z ↦ (R z).det) = fun z ↦ ∑ σ, F σ z := funext fun z ↦ Matrix.det_apply' _
  rw [he]
  let d (σ : Equiv.Perm ι) : ℂ := if σ = 1 then Q.trace else 0
  have hd : (∑ σ, d σ) = Q.trace := by simp [d]
  rw [← hd]
  apply HasDerivAt.fun_sum (A := F) (A' := d)
  intro σ _
  by_cases hh : σ = 1
  · subst σ
    have ht := UnitDerivative.prod (f := fun i z ↦ R z i i) (d := fun i ↦ Q i i)
      Finset.univ (fun i _ ↦ ⟨by rw [h₀,Matrix.one_apply_eq],h i i⟩)
    simpa [F,d] using (show HasDerivAt (fun z ↦ ∏ i, R z i i) Q.trace 0 from ht.derivative)
  have hn : ∃ i : ι, σ i ≠ i := by
    by_contra! hu
    exact hh (Equiv.ext hu)
  obtain ⟨i,hi⟩ := hn
  have h' : σ (σ i) ≠ σ i := fun h ↦ hi (σ.injective h)
  have hz := deriv_zero (f := fun j z ↦ R z (σ j) j) Finset.univ
    (fun _ ↦ (h _ _).differentiableAt) i (σ i) (Finset.mem_univ _) (Finset.mem_univ _)
    hi.symm (by rw [h₀,Matrix.one_apply_ne hi]) (by rw [h₀,Matrix.one_apply_ne h'])
  simpa only [F,d,ite_eq_right hh,mul_zero] using hz.const_mul ((σ.sign:ℤ):ℂ)

theorem det_deriv (p : Module.End ℂ V) (c : ℂ) :
    UnitDerivative (fun z ↦ LinearMap.det (1 + (z*c) • p)) (c * LinearMap.trace ℂ V p) := by
  let b := Module.finBasis ℂ V
  let Q := LinearMap.toMatrix b b p
  simp_rw [← LinearMap.det_toMatrix b,LinearMap.trace_eq_matrix_trace ℂ b]
  rw [← smul_eq_mul,← Matrix.trace_smul]
  apply matrix_deriv
  · simp
  intro i j
  simp only [map_add,map_smul,LinearMap.toMatrix_one,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]
  have h := ((hasDerivAt_id' (0:ℂ)).mul_const c).mul_const (Q i j)
  simpa only [one_mul] using h.const_add ((1 : Matrix _ _ ℂ) i j)

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
