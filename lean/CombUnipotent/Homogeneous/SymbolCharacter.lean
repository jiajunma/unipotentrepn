import CombUnipotent.Homogeneous.SymbolAlgebra

/-! # A coordinate tuple determines a character -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {ι κ : Type*} {A : CoordAlg K X} {χ : A →ₐ[K] K} {r : X → ι → K}

theorem HasValue.substitute {z : ι → K} (h : ∀ i, HasValue χ (fun x ↦ r x i) (z i))
    (p : MvPolynomial ι K) :
    HasValue χ (fun x ↦ MvPolynomial.eval (r x) p) (MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact HasValue.constant _ _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | mul_X _ j ih => simp only [map_mul,MvPolynomial.eval_X]; exact ih.mul (h j)

/-- Evaluation at x agrees with a character as soon as each generator
has its required value. -/
theorem at_symbols (χ : symbols r →ₐ[K] K) (x : X)
    (h : ∀ i, HasValue χ (fun y ↦ r y i) (r x i)) : evalAt (symbols r) x = χ := by
  apply AlgHom.ext
  intro f
  obtain ⟨p,hp⟩ := symbols_iff.mp f.property
  have hv : HasValue χ f.val (f.val x) := by
    rw [← funext hp]
    exact HasValue.substitute h p
  exact hv.unique (show HasValue χ f.val (χ f) from ⟨f.property,rfl⟩)

theorem symbols_separate (h : Function.Injective r) : Separates (symbols r) := by
  intro x y he
  apply h
  exact funext fun i ↦ DFunLike.congr_fun he ⟨_,symbol_mem r i⟩

theorem symbols_finite (r : X → ι → K) [Finite ι] : Algebra.FiniteType K (symbols r) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

end BMSZ.Homogeneous
