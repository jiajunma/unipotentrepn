import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Coordinate projections on a sum of simple matrix representations -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Module A (V i)] [∀ i, IsSimpleModule A (V i)]
  [∀ i, IsScalarTower ℂ A (V i)]

/-- The family is already distinguished by ordinary matrix traces. -/
def Distinguished (A : Type) [Ring A] [Algebra ℂ A] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module A (V i)]
    [∀ i, IsScalarTower ℂ A (V i)] : Prop :=
  ∀ i j, (∀ a : A, LinearMap.trace ℂ (V i) (Algebra.lsmul ℂ ℂ (V i) a) =
    LinearMap.trace ℂ (V j) (Algebra.lsmul ℂ ℂ (V j) a)) → i = j

variable (h : Distinguished A V)

include h in
omit [Fintype ι] [∀ i, FiniteDimensional ℂ (V i)] in
theorem no_cross {i j : ι} (hij : i ≠ j) (u : V i →ₗ[A] V j) :
    u = 0 := by
  by_contra hn
  let e := LinearEquiv.ofBijective (u.restrictScalars ℂ)
    (LinearMap.bijective_of_ne_zero (f := u) hn)
  apply hij (h i j _)
  intro a
  let p := Algebra.lsmul ℂ ℂ (V i) a
  have he : e.conj p = Algebra.lsmul ℂ ℂ (V j) a := by
    ext x
    change u (a • e.symm x) = a • x
    rw [map_smul]
    exact congrArg (a • ·) (e.apply_symm_apply x)
  exact (LinearMap.trace_conj' p e).symm.trans (congrArg (LinearMap.trace ℂ (V j)) he)

include h in
omit [∀ i, FiniteDimensional ℂ (V i)] in
theorem diagonal (u : Module.End A (∀ i, V i)) (x : ∀ i, V i) (j : ι) :
    u x j = u (Pi.single j (x j)) j := by
  have e (i : ι) (hij : i ≠ j) (v : V i) : u (Pi.single i v) j = 0 :=
    DFunLike.congr_fun (no_cross h hij ((LinearMap.proj j).comp
      (u.comp (LinearMap.single A V i)))) v
  calc
    u x j = u (∑ i, Pi.single i (x i)) j := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j]
      · exact fun i _ hij ↦ e i hij _
      simp

include h in
omit [∀ i, FiniteDimensional ℂ (V i)] in
theorem projection_commutes (u : Module.End A (∀ i, V i)) (x : ∀ i, V i) (j : ι) :
    Pi.single j (u x j) = u (Pi.single j (x j)) := by
  funext i
  by_cases he : i = j
  · subst i
    rw [Pi.single_eq_same]
    exact diagonal h u x j
  rw [Pi.single_eq_of_ne he]
  exact (DFunLike.congr_fun (no_cross h (Ne.symm he) ((LinearMap.proj i).comp
    (u.comp (LinearMap.single A V j)))) (x j)).symm

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
