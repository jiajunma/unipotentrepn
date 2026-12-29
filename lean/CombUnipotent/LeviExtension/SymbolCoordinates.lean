import CombUnipotent.LeviExtension.SymbolPoint

/-! # Comparing the scaled operator action with the polynomial coordinate action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y Z : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [AddCommGroup Z] [Module ℂ Z] (D : Z →ₗ[ℂ] End Plane Y)


variable {I U : Type} [AddCommGroup U] [Module ℂ U]
  [Module (MvPolynomial I ℂ) U] [IsScalarTower ℂ (MvPolynomial I ℂ) U]
  (σ : Y →ₗ[ℂ] U)

/-- A subspace invariant under the individual coordinates is a module
over the polynomial ring. -/
theorem polynomial_stable (P : Submodule ℂ U)
    (h : ∀ i : I, ∀ u ∈ P, (MvPolynomial.X i : MvPolynomial I ℂ) • u ∈ P)
    (p : MvPolynomial I ℂ) : ∀ u ∈ P, p • u ∈ P := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro u hu
    rw [show MvPolynomial.C c = algebraMap ℂ (MvPolynomial I ℂ) c from rfl,
      IsScalarTower.algebraMap_smul]
    exact P.smul_mem c hu
  | add p q hp hq =>
    intro u hu
    rw [add_smul]
    exact P.add_mem (hp u hu) (hq u hu)
  | mul_X p i hp =>
    intro u hu
    rw [mul_smul]
    exact hp _ (h i u hu)

variable (hσ : ∀ i : I, ∃ z, ∀ y, σ (D z y) = (MvPolynomial.X i : MvPolynomial I ℂ) • σ y)

include hσ in
theorem polynomial_image (P : Submodule (part D) Y) :
    ∀ p : MvPolynomial I ℂ, ∀ u ∈ ((coefficients D P).restrictScalars ℂ).map σ,
      p • u ∈ ((coefficients D P).restrictScalars ℂ).map σ := by
  apply polynomial_stable
  rintro i _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz⟩ := hσ i
  exact ⟨D z y,coefficients_stable D P z y hy,hz y⟩

include hσ in
theorem span_onto (P : Submodule (part D) Y)
    (B : Finset U) (hB : Submodule.span (MvPolynomial I ℂ) (B : Set U) = ⊤)
    (h : ∀ b ∈ B, ∃ y ∈ P, σ y = b) :
    ∀ x, ∃ y ∈ P, σ y = x := by
  let A := ((coefficients D P).restrictScalars ℂ).map σ
  let W : Submodule (MvPolynomial I ℂ) U :=
    { carrier := A
      zero_mem' := A.zero_mem
      add_mem' := A.add_mem
      smul_mem' := polynomial_image D σ hσ P }
  have he : ⊤ ≤ W := hB.ge.trans (Submodule.span_le.mpr (fun b hb ↦ h b hb))
  exact fun x ↦ he (show x ∈ ⊤ from Submodule.mem_top)

include hσ in
/-- The comparison only uses that the coordinate action is obtained
from Lie operators at this point. The kernel is specified on $Y$. -/
theorem finite_of_polynomial (hs : Function.Surjective σ)
    (hk : σ.ker = (pointRelations Y).restrictScalars ℂ)
    (hf : Module.Finite (MvPolynomial I ℂ) U) : Module.Finite (part D) (symbolPoint D) := by
  classical
  obtain ⟨B,hB⟩ := hf.fg_top
  choose f hf using hs
  let q := (relations D).mkQ
  let P := Submodule.span (part D) (B.image f : Set Y)
  have ho := span_onto D σ hσ P B hB (fun b hb ↦
    ⟨f b,Submodule.subset_span (Finset.mem_image_of_mem f hb),hf b⟩)
  apply Module.Finite.of_fg_top
  refine ⟨(B.image f).image q,?_⟩
  rw [Finset.coe_image,← Submodule.map_span]
  apply top_unique
  intro u _
  obtain ⟨x,rfl⟩ := (relations D).mkQ_surjective u
  obtain ⟨y,hy,he⟩ := ho (σ x)
  refine ⟨y,hy,?_⟩
  have hm : y-x ∈ σ.ker := by
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  rw [hk] at hm
  exact (point_eq D _ _).mpr (mem_point.mp hm)

end BMSZ.Theory.LeviExtension.CompactLift
