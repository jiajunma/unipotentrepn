import CombUnipotent.AC.ReesTensorTypes
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-! # Compact multiplicities from an embedding in the admissible two-parameter space
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module TensorProduct
open scoped TensorProduct Classical
open BMSZ.Analysis.SectionTen.HarishChandra

/-- Polynomial parameters for the two axes in S3. -/
abbrev Plane := MvPolynomial (Fin 2) ℂ

variable {G A M E : Type} [Group G] [Ring A] [Algebra ℂ A] [AddCommGroup M]
    [Module A M] [AddCommGroup E] [Module ℂ E]
    (τ : Plane →ₐ[ℂ] A) (v : G →* Aˣ) (u : G →* End ℂ E)
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] Plane ⊗[ℂ] E)
    (hj : Function.Injective j)
    (hP : ∀ r : Plane, ∀ x : M, j (τ r • x : M) = r • j x)
    (he : ∀ g x, j (operators v (ModuleCat.of A M) g x) = (u g).lTensor Plane (j x))

theorem plane_image (r : Plane) :
    τ r ∈ Algebra.adjoin ℂ ({τ (MvPolynomial.X 0),τ (MvPolynomial.X 1)} : Set A) := by
  let T := Algebra.adjoin ℂ ({τ (MvPolynomial.X 0),τ (MvPolynomial.X 1)} : Set A)
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,τ.commutes]
    exact T.algebraMap_mem _
  | add r s hr hs =>
    rw [map_add]
    exact T.add_mem hr hs
  | mul_X r i hr =>
    rw [map_mul]
    apply T.mul_mem hr
    apply Algebra.subset_adjoin
    fin_cases i <;> simp

include hj hP he in
theorem embedded_types (ht : FiniteTypes u) :
    familyTypes (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) v (ModuleCat.of A M) := by
  let X := underlying (algebraMap ℂ A) (ModuleCat.of A M)
  let B := Algebra.adjoin ℂ ({τ (MvPolynomial.X 0),τ (MvPolynomial.X 1)} : Set A)
  letI : Module Plane X := Module.compHom M τ.toRingHom
  letI : Module B X := Module.compHom M B.val.toRingHom
  have h (r : Plane) : ∃ b : B, ∀ x : X, r • x = b • x :=
    ⟨⟨τ r,plane_image τ r⟩,fun _ ↦ rfl⟩
  intro W _ _ _ ρ
  obtain ⟨S,hS,hf⟩ := tensor_types (P := Plane) (M := X) u
    (operators v (ModuleCat.of A M)) ht j hj hP he ρ
  obtain ⟨U,hU,hsub⟩ := enlarge_scalars h S hS
  exact ⟨U,hU,fun f hf' w ↦ hsub _ (hf f hf' w)⟩

end BMSZ.AC.Rees
