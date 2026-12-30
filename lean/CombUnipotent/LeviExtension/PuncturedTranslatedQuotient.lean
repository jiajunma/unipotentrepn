import CombUnipotent.LeviExtension.SplitSymbolQuotient
import CombUnipotent.LeviExtension.SectionTranslateEquiv
import CombUnipotent.LeviExtension.SectionTranslateQuotient
import CombUnipotent.LeviExtension.LaurentTranslateEvaluation
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The nonzero Laurent fibre at a translated geometric point -/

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
/-- On the Laurent covariants at the conjugate by a geometric cover point of a nonzero split fibre, compute the image of every relation and the quotient isomorphism with the middle fibre, on all representatives and all Laurent singles. -/
theorem punctured_translated_quotient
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
        let P := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm
          (geometricConjugation s χ (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)) c
        let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c
        let E₀ := ((covariantEvaluation hE hl D).baseChange Ω).comp v
        let tχ := covariantTranslatePoint hE hcover hl
          (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)) χ
        P.map (E₀.comp tχ) = middleFibreRelations N y ∧
          ∃ w : ((Ω ⊗[ℂ] ↥M) ⧸ P) ≃ₗ[Ω] ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N y),
            (∀ x : Ω ⊗[ℂ] ↥M, w (P.mkQ x) = (middleFibreRelations N y).mkQ (E₀ (tχ x))) ∧
            (∀ (z : Ω) (i : ℤ) (f : ↥F),
              w (P.mkQ (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f))) =
                (middleFibreRelations N y).mkQ (c ^ i • (z • regularPointMap χ N f.val))) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  have hsplit := split_symbol_quotient hE s hs hn c hc₀ y hy hcover hl hc ρ hρ hgen
  dsimp only at hsplit
  obtain ⟨J, hJ, hm, hmap, w, hw, hws⟩ := hsplit
  let D : H → End ℂ N := fun h ↦ ρ h⁻¹
  let D' := fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h)
  let F := covariantModule hE hl D
  let M := covariantModule hE hl D'
  let φ := extension (Poly (middle Q E)) N
  let x := c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y
  let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c
  let E₀ := ((covariantEvaluation hE hl D).baseChange Ω).comp v
  let tχ := covariantTranslatePoint hE hcover hl D' χ
  let P := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm
    (geometricConjugation s χ x) c
  let P₀ := sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm x c
  have htrans : P.map tχ = P₀ := by
    exact section_translate_equiv hE hcover hl D' φ (T 1) (T (-1)) hm χ x c
  have hmap' : P.map (E₀.comp tχ) = middleFibreRelations N y := by
    calc
      P.map (E₀.comp tχ) = (P.map tχ).map E₀ := by
        exact Submodule.map_comp tχ E₀ P
      _ = P₀.map E₀ := by rw [htrans]
      _ = middleFibreRelations N y := hmap
  have hquot := section_translate_quotient hE hcover hl D' φ
    (T 1) (T (-1)) hm χ x c
  dsimp only at hquot
  obtain ⟨e, he⟩ := hquot
  let w' := e.trans w
  have hrep : ∀ z : Ω ⊗[ℂ] ↥M,
      w' (P.mkQ z) = (middleFibreRelations N y).mkQ (E₀ (tχ z)) := by
    intro z
    calc
      w' (P.mkQ z) = w (e (P.mkQ z)) := rfl
      _ = w (P₀.mkQ (tχ z)) := by rw [he z]
      _ = _ := hw (tχ z)
  have hle := laurent_translate_evaluation (Ω := Ω) hE s hcover hl D
  dsimp only at hle
  have hsingle : ∀ (z : Ω) (i : ℤ) (f : ↥F),
      w' (P.mkQ (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f))) =
        (middleFibreRelations N y).mkQ
          (c ^ i • (z • regularPointMap χ N f.val)) := by
    intro z i f
    rw [hrep]
    exact congrArg (middleFibreRelations N y).mkQ
      (hle J hJ χ c z i f)
  exact ⟨J, hJ, hm, hmap', w', hrep, hsingle⟩

end BMSZ.Theory.LeviExtension.CompactBase
