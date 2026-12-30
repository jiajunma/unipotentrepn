import CombUnipotent.LeviExtension.PuncturedTranslatedQuotient
import CombUnipotent.LeviExtension.TotalTensorFibre
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TotalValue

/-! # The relative tensor fibre of the Laurent covariants at a translated split point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The relative tensor fibre of the Laurent covariants at a translated split point. -/
theorem punctured_fibre
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (c : Ω) (hc₀ : c ≠ 0)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (hy : IsNilpotent y)
    (hcover : ClassicalCover s)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) N)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        ρ h⁻¹ ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • ρ h⁻¹ n) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    let D : H → End ℂ N := fun h ↦ ρ h⁻¹
    let F := covariantModule hE hl D
    let M := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
    ∃ (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F)),
      (∀ (i : ℤ) (f : ↥F) (g : G),
        (J.symm (Finsupp.single i f)).val g =
          (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
            (Finsupp.single i (f.val g))) ∧
      ∃ hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M,
        let X := geometricConjugation s χ
          (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
        let R := MvPolynomial (Option (Dual ℂ (End ℂ V))) ℂ
        letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
        letI : Module R ↥M := Module.compHom ↥M
          (MvPolynomial.aeval (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)))).toRingHom
        letI : Algebra R Ω := (MvPolynomial.aeval (totalValue X c)).toRingHom.toAlgebra
        letI : Algebra (Poly (middle Q E)) Ω :=
          (MvPolynomial.aeval (fun b : Coordinate (middle Q E) ↦ read b y)).toRingHom.toAlgebra
        let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c
        let E₀ := ((covariantEvaluation hE hl D).baseChange Ω).comp v
        let tχ := covariantTranslatePoint hE hcover hl
          (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)) χ
        ∃ (e : (Ω ⊗[R] ↥M) ≃ₗ[Ω] (Ω ⊗[Poly (middle Q E)] N))
            (p : (Ω ⊗[ℂ] N) →ₗ[Ω] (Ω ⊗[Poly (middle Q E)] N)),
          (∀ (z : Ω) (n : N), p (z ⊗ₜ[ℂ] n) = z ⊗ₜ[Poly (middle Q E)] n) ∧
          (∀ (z : Ω) (f : ↥M), e (z ⊗ₜ[R] f) = p (E₀ (tχ (z ⊗ₜ[ℂ] f)))) ∧
          (∀ (z : Ω) (i : ℤ) (f : ↥F),
            e (z ⊗ₜ[R] J.symm (Finsupp.single i f)) =
              p (c ^ i • (z • regularPointMap χ N f.val))) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let D : H → End ℂ N := fun h ↦ ρ h⁻¹
  let F := covariantModule hE hl D
  let M := covariantModule hE hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
  have hbase := punctured_translated_quotient hE s hs hn c hc₀ y hy hcover χ hl hc
    ρ hρ hgen
  dsimp only at hbase
  obtain ⟨J, hJ, hm, hP, w, hw, hws⟩ := hbase
  let X := geometricConjugation s χ
    (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
  let R := MvPolynomial (Option (Dual ℂ (End ℂ V))) ℂ
  letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
  letI : Module R ↥M := Module.compHom ↥M
    (MvPolynomial.aeval (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)))).toRingHom
  letI : Algebra R Ω :=
    (MvPolynomial.aeval (totalValue X c)).toRingHom.toAlgebra
  letI : Algebra (Poly (middle Q E)) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate (middle Q E) ↦ read b y)).toRingHom.toAlgebra
  let P := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm X c
  let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c
  let E₀ := ((covariantEvaluation hE hl D).baseChange Ω).comp v
  let tχ := covariantTranslatePoint hE hcover hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)) χ
  have ht := total_tensor_fibre (laurentSymbol hE s N) (T 1) (T (-1)) M hm X c
  dsimp only at ht
  obtain ⟨L, hL⟩ := ht
  have hmid := middle_tensor_fibre N y
  obtain ⟨μ, hμ⟩ := hmid
  let e : (Ω ⊗[R] ↥M) ≃ₗ[Ω] (Ω ⊗[Poly (middle Q E)] N) :=
    L.symm.trans (w.trans μ)
  let p : (Ω ⊗[ℂ] N) →ₗ[Ω] (Ω ⊗[Poly (middle Q E)] N) :=
    μ.toLinearMap.comp (middleFibreRelations N y).mkQ
  have hinv (z : Ω) (g : ↥M) :
      L.symm (z ⊗ₜ[R] g) = P.mkQ (z ⊗ₜ[ℂ] g) := by
    apply L.injective
    simp only [LinearEquiv.apply_symm_apply]
    exact (hL z g).symm
  refine ⟨J, hJ, hm, ?_⟩
  dsimp only
  refine ⟨e, p, ?_, ?_, ?_⟩
  · intro z n
    change μ ((middleFibreRelations N y).mkQ (z ⊗ₜ[ℂ] n)) =
      z ⊗ₜ[Poly (middle Q E)] n
    exact hμ z n
  · intro z f
    change e (z ⊗ₜ[R] f) = p (E₀ (tχ (z ⊗ₜ[ℂ] f)))
    calc
      e (z ⊗ₜ[R] f) = μ (w (L.symm (z ⊗ₜ[R] f))) := rfl
      _ = μ (w (P.mkQ (z ⊗ₜ[ℂ] f))) := by rw [hinv z f]
      _ = μ ((middleFibreRelations N y).mkQ (E₀ (tχ (z ⊗ₜ[ℂ] f)))) := by
        rw [hw]
      _ = p (E₀ (tχ (z ⊗ₜ[ℂ] f))) := rfl
  · intro z i f
    change e (z ⊗ₜ[R] J.symm (Finsupp.single i f)) =
      p (c ^ i • (z • regularPointMap χ N f.val))
    calc
      e (z ⊗ₜ[R] J.symm (Finsupp.single i f)) =
          μ (w (L.symm (z ⊗ₜ[R] J.symm (Finsupp.single i f)))) := rfl
      _ = μ (w (P.mkQ (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f)))) := by
        rw [hinv z]
      _ = μ ((middleFibreRelations N y).mkQ
          (c ^ i • (z • regularPointMap χ N f.val))) := by
        rw [hws]
      _ = p (c ^ i • (z • regularPointMap χ N f.val)) := rfl

end BMSZ.Theory.LeviExtension.CompactBase
