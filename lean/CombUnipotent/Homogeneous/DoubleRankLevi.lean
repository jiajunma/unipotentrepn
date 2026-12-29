import CombUnipotent.Homogeneous.DoubleRankActual
import CombUnipotent.LeviExtension.Actual

/-! # The source of doubling for an arbitrary action on the Levi multiplicity spaces -/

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
open Theory.LeviExtension Analysis.SectionTen.HarishChandra
attribute [local instance] jointModule joint_tower

variable {L : Type} [Group L] {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {τ : L →* (E →L[ℂ] E)}
variable {H : Type} [Group H] {p : A.G × H →* L}
  {R I : Type} [AddCommGroup R] [Module ℂ R] [Fintype I]
  {Q₀ : Paths R H I} {B : Analysis.SectionTen.Moment.Differential Q₀ (linearAction p τ)}
  {F : Layers A.V E} {z : SYD.Cycle}
variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
variable (d : A.CoverData) (d' : U.CoverData)

/-- Read the actual geometric sum on the same filtration as the
full Levi symbol. No scalar action on the second factor is required. -/
theorem geometricSum_joint (Z : ZeroSection d F B)
    (c : CasselmanWallach d (restriction p τ))
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has (restriction p τ) z) :
    jointReads A.V R F.Gr (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))) z ∧
    geometricSum h a u d Z.good.compact = doubleFactor b •
      ((1 : ℂ) ⊗ₜ[ℤ] inductionMap b.dual (kappa b xs.sum (q.1+q.2)) z) := by
  obtain ⟨v,hv,_⟩ := WavefrontRow.marked d _ ha
  exact ⟨Z.actual ha,geometricSum_actual d h a u (Deck.genuine_of_class d c hv) ha Z.good⟩

/-- The common filtration works for every choice of derivatives
of the second factor, including a trivial or zero-dimensional factor. -/
theorem geometricSum_levi (c : CasselmanWallach d (restriction p τ))
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has (restriction p τ) z) :
    ∃ F : Layers A.V E, Invariant (restriction p τ) F ∧
      ∀ {R I : Type} [AddCommGroup R] [Module ℂ R] [Fintype I]
      {Q : Paths R H I} (B : Analysis.SectionTen.Moment.Differential Q (linearAction p τ)),
      ∃ Z : ZeroSection d F B,
        jointReads A.V R F.Gr (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))) z ∧
        geometricSum h a u d Z.good.compact = doubleFactor b •
          ((1 : ℂ) ⊗ₜ[ℤ] inductionMap b.dual (kappa b xs.sum (q.1+q.2)) z) := by
  obtain ⟨F,hi,hz⟩ := zero_section c
  refine ⟨F,hi,?_⟩
  intro R I _ _ _ Q B
  exact ⟨hz B,geometricSum_joint h a u d (hz B) c ha⟩

end BMSZ.Homogeneous
