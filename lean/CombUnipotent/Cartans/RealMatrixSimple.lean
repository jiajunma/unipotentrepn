import CombUnipotent.Cartans.RealMatrixMaximal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.Separable

/-! # An eigenbasis and the centralizer of a simple-spectrum endomorphism -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {X : End ℂ V}

theorem count (h : X.charpoly.Separable) :
    Fintype.card X.Eigenvalues = finrank ℂ V := by
  let e : X.Eigenvalues ≃ X.charpoly.roots.toFinset :=
    Equiv.subtypeEquiv (Equiv.refl _) fun z ↦ by
      change X.HasEigenvalue z ↔ z ∈ X.charpoly.roots.toFinset
      rw [Multiset.mem_toFinset,Polynomial.mem_roots X.charpoly_monic.ne_zero,
        hasEigenvalue_iff_isRoot_charpoly]
  rw [Fintype.card_congr e,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h),
    ← (IsAlgClosed.splits X.charpoly).natDegree_eq_card_roots,LinearMap.charpoly_natDegree]

def eigenbasis (X : End ℂ V) (h : X.charpoly.Separable) (v : X.Eigenvalues → V)
    (hv : ∀ i, X.HasEigenvector i.val (v i)) :
    {b : Basis X.Eigenvalues ℂ V // ⇑b = v} := by
  let li := X.eigenvectors_linearIndependent' _ Subtype.val_injective v hv
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v li (count h),
    coe_basisOfLinearIndependentOfCardEqFinrank' v li (count h)⟩

theorem coord (b : Basis X.Eigenvalues ℂ V) (hb : ∀ i, X (b i) = i.val • b i)
    (i : X.Eigenvalues) (x : V) :
    b.equivFun (X x) i = i.val * b.equivFun x i := by
  have he : (b.coord i).comp X = i.val • b.coord i := by
    apply b.ext
    intro j
    by_cases h : j = i <;> simp [hb,h,Ne.symm]
  exact DFunLike.congr_fun he x

theorem line (b : Basis X.Eigenvalues ℂ V) (hb : ∀ i, X (b i) = i.val • b i)
    {i : X.Eigenvalues} {x : V} (h : X x = i.val • x) :
    x = b.equivFun x i • b i := by
  have hz (j : X.Eigenvalues) (hn : j ≠ i) : b.equivFun x j = 0 := by
    have hc := coord b hb j x
    rw [h,map_smul,Pi.smul_apply,smul_eq_mul] at hc
    exact (mul_eq_mul_right_iff.mp hc).resolve_left (Subtype.val_injective.ne hn.symm)
  refine (b.sum_repr x).symm.trans ?_
  rw [sum_eq_single i]
  · rfl
  · intro j _ hn
    rw [show b.repr x j = 0 from hz j hn,zero_smul]
  · simp

theorem proportional (h : X.charpoly.Separable) {μ : ℂ} {x y : V}
    (hx : X.HasEigenvector μ x) (hy : X y = μ • y) : ∃ c : ℂ, y = c • x := by
  choose v hv using fun i : X.Eigenvalues ↦
    HasEigenvalue.exists_hasEigenvector (f := X) i.property
  obtain ⟨b,hb'⟩ := eigenbasis X h v hv
  have hb (i) : X (b i) = i.val • b i := by
    rw [show b i = v i from congrFun hb' i]
    exact HasEigenvector.apply_eq_smul (hv i)
  let i : X.Eigenvalues := ⟨μ,hasEigenvalue_of_hasEigenvector hx⟩
  have he := line b hb (i := i) (HasEigenvector.apply_eq_smul hx)
  have hn : b.equivFun x i ≠ 0 := fun hz ↦ hx.2 (he.trans (by rw [hz,zero_smul]))
  refine ⟨b.equivFun y i / b.equivFun x i,?_⟩
  exact (line b hb (i := i) hy).trans
    (by conv_rhs => arg 2; rw [he]
        rw [smul_smul,div_mul_cancel₀ _ hn])

end BMSZ.Counting.RealMatrix.Regular
