import CombUnipotent.Howe.PolynomialTarget

/-!
# Algebraic Howe duality on both individual occurrence sets

The two subtypes of labels are defined independently by maps from the
oscillator. Every paired Hom space is finite-dimensional, and its
dimension detects the exact graph of the bijection.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)

def polynomialSources : Set (SimpleLabel s) := {x | ∃ A : SimpleObject s,
  A.tag = x ∧ Z.PolynomialOccurs A.rep}

def polynomialTargets : Set (SimpleLabel t) := {y | ∃ B : SimpleObject t,
  B.tag = y ∧ Z.PolynomialTargetOccurs B.rep}

include hs ht hv

theorem pairedTargets_iff (B : SimpleObject t) :
    B.tag ∈ Z.pairedTargets ↔ Z.PolynomialTargetOccurs B.rep := by
  rw [Z.polynomial_target_occurrence hs ht B.rep hv B.simple]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨A,rfl⟩ := Quotient.exists_rep x
    exact ⟨_,_,_,A.rep,A.simple,h⟩
  rintro ⟨X,_,_,M,hm,h⟩
  let A : SimpleObject s := { carrier := X, rep := M, simple := hm }
  exact ⟨A.tag,h⟩

theorem polynomial_sources : Z.polynomialSources = Z.pairedSources := by
  ext x
  constructor
  · rintro ⟨A,rfl,h⟩
    exact (Z.pairedSources_iff hs ht hv A).mpr h
  obtain ⟨A,rfl⟩ := Quotient.exists_rep x
  exact fun h ↦ ⟨A,rfl,(Z.pairedSources_iff hs ht hv A).mp h⟩

theorem polynomial_targets : Z.polynomialTargets = Z.pairedTargets := by
  ext y
  constructor
  · rintro ⟨B,rfl,h⟩
    exact (Z.pairedTargets_iff hs ht hv B).mpr h
  obtain ⟨B,rfl⟩ := Quotient.exists_rep y
  exact fun h ↦ ⟨B,rfl,(Z.pairedTargets_iff hs ht hv B).mp h⟩

def polynomialGraph : Z.polynomialSources ≃ Z.polynomialTargets :=
  ((Set.equivOfEq (Z.polynomial_sources hs ht hv)).trans
    (Z.algebraicGraph hs ht)).trans (Set.equivOfEq (Z.polynomial_targets hs ht hv).symm)

theorem polynomialGraph_iff (x : Z.polynomialSources) (y : Z.polynomialTargets) :
    Z.polynomialGraph hs ht hv x = y ↔ Z.partners x.val y.val := by
  let u := Set.equivOfEq (Z.polynomial_sources hs ht hv) x
  let v := Set.equivOfEq (Z.polynomial_targets hs ht hv) y
  change (Set.equivOfEq (Z.polynomial_targets hs ht hv).symm) (Z.algebraicGraph hs ht u) = y ↔ _
  constructor
  · intro e
    have he := congrArg Subtype.val e
    exact (Z.algebraicGraph_iff hs ht u v).mp (Subtype.ext he)
  intro e
  have he := congrArg Subtype.val ((Z.algebraicGraph_iff hs ht u v).mpr e)
  exact Subtype.ext he

theorem polynomial_duality (A : SimpleObject s) (B : SimpleObject t)
    (ha : Z.PolynomialOccurs A.rep) (hb : Z.PolynomialTargetOccurs B.rep) :
    let x : Z.polynomialSources := ⟨A.tag,A,rfl,ha⟩
    let y : Z.polynomialTargets := ⟨B.tag,B,rfl,hb⟩
    FiniteDimensional ℂ (Z.AlgebraicPaired A.rep B.rep) ∧
      (finrank ℂ (Z.AlgebraicPaired A.rep B.rep) = 1 ↔ Z.polynomialGraph hs ht hv x = y) ∧
      (finrank ℂ (Z.AlgebraicPaired A.rep B.rep) = 0 ↔ Z.polynomialGraph hs ht hv x ≠ y) := by
  dsimp only
  rw [ne_eq,polynomialGraph_iff,partners_tag]
  exact Z.algebraic_multiplicity hs ht A.rep B.rep A.simple B.simple

end BMSZ.AC.Model
