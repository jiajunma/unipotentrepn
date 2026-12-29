import CombUnipotent.Homogeneous.DoubleRankModels
import CombUnipotent.Homogeneous.DoubleRankLevi
import CombUnipotent.Homogeneous.DoubleRankRecover
import CombUnipotent.Homogeneous.DoubleRankFlag

/-! # Comparison of both geometric lifts with an actual normalized induction -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic RallisRange OrbitFibre
open Stabilizer.FamilyBounds hiding GroupOf

variable {A U S : ClassicalGroup} {b : Analysis.Kind} {xs ys : DualPart} {q : Signs}

open Analysis.StarExact.Decay Analysis.QuotientDual PolynomialImage
open Theory
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
open Analysis.OpenCell.Compact (Direction)
open Theory.InducedUnitary Theory.SmoothInduction
open Theory.WavefrontRow.Incidence.Germs (action)
open MeasureTheory
open Theory.LeviExtension Isotropic
open Analysis.SectionTen.HarishChandra
attribute [local instance] jointModule joint_tower

variable {L : Type} [Group L]
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  {τ : L →* (E →L[ℂ] E)}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y] [T2Space Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {Q : Subgroup U.G} {D : Decomposition Q U.dk}
  {M : InducedUnitary.Sections D (action τ) (action ρ)}

variable {L' : Type} [Group L']
  {E' : Type} [AddCommGroup E'] [Module ℂ E'] [TopologicalSpace E']
  [IsTopologicalAddGroup E'] [ContinuousSMul ℂ E'] [T2Space E']
  {τ' : L' →* (E' →L[ℂ] E')}
  {Y' : Type} [AddCommGroup Y'] [Module ℂ Y'] [TopologicalSpace Y']
  [IsTopologicalAddGroup Y'] [ContinuousSMul ℂ Y'] [T2Space Y']
  {ρ' : U.G →* (Y' →L[ℂ] Y')}
  {N : InducedUnitary.Sections D (action τ') (action ρ')}
  {δ : Bool}

variable {H : Type} [Group H] {p : A.G × H →* L}
  {R I : Type} [AddCommGroup R] [Module ℂ R] [Fintype I]
  {Q₀ : Paths R H I} {B : Analysis.SectionTen.Moment.Differential Q₀ (linearAction p τ)}
  {F : Layers A.V E} {z : SYD.Cycle}
variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
variable (d : A.CoverData) (d' : U.CoverData)
variable {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
  (e : hp.adapted.space.gradingSignature = q)

include hp e in
/-- Proposition 10.5 from (9.38) on one full normalized model.
The target may be any other full realization, including a change
of the Levi representatives or an allowed determinant twist.
The restriction of the full Levi representation may have arbitrary
multiplicities. Every good source filtration gives the same answer. -/
theorem double_normalized
    (c : CasselmanWallach d (restriction p τ))
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has (restriction p τ) z)
    (m : Full M {r | Direction r}) (n : Full N {r | Direction r})
    (t : Change M N (choice U δ))
    (ho : δ = true → U.sig.kind = .B ∨ U.sig.kind = .D)
    (h938 : (Weak.actual d' (induceComplex b.dual (finrank ℂ P)
      (DualPart.momentDescent xs (q.1+q.2)))).has ρ (inductionMap b.dual (finrank ℂ P) z)) :
    ∃! y, (Weak.actual d' (doubledOrbit b xs (q.1+q.2))).has ρ' y ∧
      ∀ {F : Layers A.V E} (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype
          (restriction p τ) F),
        geometricSum h a u d g.compact = doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] y) := by
  rw [induction_shape h u hp e,induction_rank h u hp e] at h938
  have ht := normalized_transfer d' m n t ho h938
  obtain ⟨v,hv,_⟩ := WavefrontRow.marked d _ ha
  refine ⟨_,⟨ht,fun g ↦ geometricSum_actual d h a u (Deck.genuine_of_class d c hv) ha g⟩,?_⟩
  intro y hy
  exact (Weak.actual _ _).equiv hy.1 ht (ContinuousLinearEquiv.refl ℂ Y') (fun _ _ ↦ rfl)

omit [ContinuousSMul ℂ E] [T2Space E] [ContinuousSMul ℂ Y] [T2Space Y] in
include hp e in
/-- On the joint zero section, the geometric comparison determines
every coefficient of the signed formula and conversely. -/
theorem double_joint_iff (Z : ZeroSection d F B) (c : CasselmanWallach d (restriction p τ))
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has (restriction p τ) z) :
    jointReads A.V R F.Gr (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))) z ∧
      ((∃! y, (Weak.actual d' (doubledOrbit b xs (q.1+q.2))).has ρ y ∧
        geometricSum h a u d Z.good.compact = doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] y)) ↔
      (Weak.actual d' (induceComplex b.dual (finrank ℂ P)
        (DualPart.momentDescent xs (q.1+q.2)))).has ρ (inductionMap b.dual (finrank ℂ P) z)) := by
  obtain ⟨v,hv,_⟩ := WavefrontRow.marked d _ ha
  rw [induction_shape h u hp e,induction_rank h u hp e]
  exact ⟨Z.actual ha,geometricSum_iff h a u d d' (Deck.genuine_of_class d c hv) ha Z.good⟩

end BMSZ.Homogeneous
