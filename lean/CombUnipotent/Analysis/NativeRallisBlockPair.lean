import CombUnipotent.Analysis.NativeRallisIdempotent

/-!
# A pair of simple representations with no intertwining isomorphism

The projection onto the first coordinate commutes with every module
endomorphism. Apply the finite form of the double centralizer theorem.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {A : Type} [Ring A] [Algebra ℂ A]
  {V : Bool → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Module A (V i)] [∀ i, IsSimpleModule A (V i)]
  [∀ i, IsScalarTower ℂ A (V i)]
  (h : ¬ Nonempty (V false ≃ₗ[A] V true))

include h

omit [∀ i, FiniteDimensional ℂ (V i)] [∀ i, IsScalarTower ℂ A (V i)] [Algebra ℂ A] [∀ i, Module ℂ (V i)] in
theorem off_diagonal_zero {i j : Bool} (hne : i ≠ j) (u : V i →ₗ[A] V j) :
    u = 0 := by
  by_contra hu
  let e := LinearEquiv.ofBijective u (LinearMap.bijective_of_ne_zero (f := u) hu)
  apply h
  cases i <;> cases j
  · exact (hne rfl).elim
  · exact ⟨e⟩
  · exact ⟨e.symm⟩
  · exact (hne rfl).elim

omit [∀ i, FiniteDimensional ℂ (V i)] [∀ i, IsScalarTower ℂ A (V i)] [Algebra ℂ A] [∀ i, Module ℂ (V i)] in
theorem commutes_first (u : Module.End A (∀ i, V i)) (x : ∀ i, V i) :
    Pi.single false (u x false) = u (Pi.single false (x false)) := by
  have e (i j : Bool) (hn : i ≠ j) (y : V i) : u (Pi.single i y) j = 0 :=
    DFunLike.congr_fun (off_diagonal_zero h hn ((LinearMap.proj j).comp
      (u.comp (LinearMap.single A V i)))) y
  funext i
  cases i
  · rw [Pi.single_eq_same]
    calc
      u x false = u (∑ i, Pi.single i (x i)) false := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum,Finset.sum_apply,Finset.sum_eq_single false]
        · exact fun i _ hi ↦ e i false hi _
        simp
  rw [Pi.single_eq_of_ne (by decide : true ≠ false)]
  exact (e false true (by decide : false ≠ true) _).symm

theorem split_first :
    ∃ a : A, (∀ x : V false, a • x = x) ∧ (∀ y : V true, a • y = 0) := by
  let W := ∀ i, V i
  let p : Module.End (Module.End A W) W :=
    { toFun := fun x ↦ Pi.single false (x false)
      map_add' := fun x y ↦ map_add (LinearMap.single A V false) (x false) (y false)
      map_smul' := fun f x ↦ commutes_first h f x }
  have : Module.Finite (Module.End A W) W := .of_restrictScalars_finite ℂ _ _
  obtain ⟨a,ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) p
  have he (x : ∀ i, V i) : a • x = Pi.single false (x false) := DFunLike.congr_fun ha x
  refine ⟨a,fun x ↦ ?_,fun y ↦ ?_⟩
  · simpa only [Pi.smul_apply,Pi.single_eq_same] using congrFun (he (Pi.single false x)) false
  simpa only [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : true ≠ false)] using
    congrFun (he (Pi.single true y)) true

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
