import CombUnipotent.LeviExtension.PuncturedFibre
import CombUnipotent.LeviExtension.PuncturedWittPoint
import CombUnipotent.LeviExtension.TotalTensorFibre
import CombUnipotent.LeviExtension.SplitSymbolQuotient
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TotalValue

/-! # Exact support of the full punctured Laurent tensor at every extension-valued matrix -/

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
/-- Exact support of the full punctured Laurent tensor at every extension-valued matrix. -/
theorem punctured_fibre_support [IsAlgClosed Ω]
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (c : Ω) (hc₀ : c ≠ 0)
    (hcover : ClassicalCover s)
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
    let M := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
    ∃ hm : ∀ b : laurentRing hE s N, ∀ f ∈ M, b.val • f ∈ M,
      ∀ X : Ω ⊗[ℂ] End ℂ V,
        let R := MvPolynomial (Option (Dual ℂ (End ℂ V))) ℂ
        letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
        letI : Module R ↥M := Module.compHom ↥M
          (MvPolynomial.aeval (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)))).toRingHom
        letI : Algebra R Ω := (MvPolynomial.aeval (totalValue X c)).toRingHom.toAlgebra
        Nontrivial (Ω ⊗[R] ↥M) ↔
          ∃ (χ : CoverRing.ring s →ₐ[ℂ] Ω) (y : Ω ⊗[ℂ] End ℂ (middle Q E)),
            IsNilpotent y ∧
            geometricConjugation s χ
              (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) = X ∧
            letI : Algebra (Poly (middle Q E)) Ω :=
              (MvPolynomial.aeval (fun b : Coordinate (middle Q E) ↦ read b y)).toRingHom.toAlgebra
            Nontrivial (Ω ⊗[Poly (middle Q E)] N) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let D : H → End ℂ N := fun h ↦ ρ h⁻¹
  let M := covariantModule hE hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
  have hsplit :=
    split_symbol_quotient hE s hs hn c hc₀
      (0 : Ω ⊗[ℂ] End ℂ (middle Q E))
      (show IsNilpotent (0 : Ω ⊗[ℂ] End ℂ (middle Q E)) from ⟨1, pow_one _⟩)
      hcover hl hc ρ hρ hgen
  try dsimp only at hsplit
  obtain ⟨J, hJ, hm, hmap, w, hw, hsingle⟩ := hsplit
  refine ⟨hm, ?_⟩
  intro X
  constructor
  · intro hnt
    have hP : sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm X c ≠ ⊤ := by
      obtain ⟨L, hL⟩ := total_tensor_fibre (laurentSymbol hE s N) (T 1) (T (-1)) M hm X c
      have hq := (L.toEquiv.nontrivial_congr).mpr hnt
      simpa only [Submodule.Quotient.nontrivial_iff] using hq
    obtain ⟨χ, y, hy, hEq⟩ := punctured_witt_point hE s hcover hs hn hc₀ M hm hP
    subst X
    refine ⟨χ, y, hy, rfl, ?_⟩
    have pf := punctured_fibre hE s hs hn c hc₀ y hy hcover χ hl hc ρ hρ hgen
    try dsimp only at pf
    obtain ⟨J', hJ', hm', e, p, hp, he, hlast⟩ := pf
    exact (e.toEquiv.nontrivial_congr).mp hnt
  · rintro ⟨χ, y, hy, hEq, hmid⟩
    subst X
    have pf := punctured_fibre hE s hs hn c hc₀ y hy hcover χ hl hc ρ hρ hgen
    try dsimp only at pf
    obtain ⟨J', hJ', hm', e, p, hp, he, hlast⟩ := pf
    exact (e.toEquiv.nontrivial_congr).mpr hmid

end BMSZ.Theory.LeviExtension.CompactBase
