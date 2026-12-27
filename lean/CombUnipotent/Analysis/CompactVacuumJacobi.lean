import CombUnipotent.Analysis.CompactVacuumWeyl

/-! # Jacobi's formula for a compact matrix path in left logarithmic coordinates -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two.Fock

open Heisenberg Real Finset

variable {l : ℕ}


open Matrix Equiv

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {M : ℝ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {t : ℝ}

theorem moved_away {σ : Perm ι} (hs : σ ≠ 1) (i : ι) : ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hs
  ext j
  change σ j = j
  by_cases he : j = i
  · subst j
    by_contra hh
    exact hh (σ.injective (h _ hh))
  exact h _ he

theorem jacobi_one (he : M t = 1)
    (hd : ∀ i j, HasDerivAt (fun s ↦ M s i j) (A i j) t) :
    HasDerivAt (fun s ↦ (M s).det) A.trace t := by
  let d (σ : Perm ι) := ∑ i, (∏ j ∈ univ.erase i, M t (σ j) j) • A (σ i) i
  have e : ∑ σ : Perm ι, (Perm.sign σ) • d σ = A.trace := by
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [d,he,trace,Matrix.one_apply,Perm.one_apply]
    intro σ _ h
    have hz : d σ = 0 := by
      apply sum_eq_zero
      intro i _
      obtain ⟨j,hj,hj'⟩ := moved_away h i
      rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (by rw [he,Matrix.one_apply,ite_eq_right hj']),
        zero_smul]
    rw [hz,smul_zero]
  simp_rw [det_apply]
  rw [← e]
  refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.fun_const_smul _ ?_
  exact HasDerivAt.fun_finsetProd (fun i _ ↦ hd (σ i) i)

theorem jacobi (hn : (M t).det ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun s ↦ M s i j) ((A*M t) i j) t) :
    HasDerivAt (fun s ↦ (M s).det) (A.trace * (M t).det) t := by
  have he := Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr hn)
  have h (i j) : HasDerivAt (fun s ↦ (M s * (M t)⁻¹) i j) (A i j) t := by
    have e : ((A*M t)*(M t)⁻¹) i j = A i j := by rw [Matrix.mul_assoc,he,Matrix.mul_one]
    rw [← e]
    simp only [Matrix.mul_apply (N := (M t)⁻¹)]
    exact HasDerivAt.fun_sum fun k _ ↦ (hd i k).mul_const _
  have ht := (jacobi_one (M:=fun s ↦ M s * (M t)⁻¹) he h).mul_const (M t).det
  have ee := Matrix.nonsing_inv_mul (M t) (isUnit_iff_ne_zero.mpr hn)
  simpa only [← Matrix.det_mul,Matrix.mul_assoc,ee,Matrix.mul_one] using ht

end BMSZ.Analysis.Symplectic.Two.Fock
