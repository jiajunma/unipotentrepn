import CombUnipotent.Homogeneous.DoubleRankInput

/-! # Individual geometric terms of Proposition 10.5 on actual classical groups -/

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

variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)

variable {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly A.V) X]
  [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly A.V) X]
  {w : A.native.K → X →+ X} (d : A.CoverData)

/-- The actual two geometric maps at one signature. The input is
the associated class of the tested action, including its ideal layers. -/
def geometricTest (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
    (d : A.CoverData) (w : A.native.K → X →+ X)
    (p : ↥(middleSignatures b xs.sum)) (δ : Bool) :
    ℂ ⊗[ℤ] SYD.Cycle :=
  let hs := native_source_classical (testGroup_source h a p)
  let hρ := src_covers d.standard.line (testGroup h p)
  fullWeak (dualCover (tgt U (testGroup h p))) _
    (standardDouble h a u p (associatedClass hs hρ _ (testAction A w δ)))

variable (p : ↥(middleSignatures b xs.sum))

theorem geometricTest_sum
    (hv : Cycle.Valid (shared A) (compact d.standard.line)
      (DualPart.momentDescent xs (finrank ℂ A.V)) w)
    {z : SYD.Cycle}
    (hz : (orbitRanks A.space (DualPart.momentDescent xs (finrank ℂ A.V))).reads X z) :
    (if b = .C ∨ b = .M then geometricTest h a u d w p false + geometricTest h a u d w p true
      else geometricTest h a u d w p false) = signatureRanks A.space U.space b xs z p := by
  have hd := testGroup_source h a p
  have he := symbol_change_vacuum d hd hv
  have hs := native_source_classical hd
  have hρ := src_covers d.standard.line (testGroup h p)
  have eq := signature_read (native_good h a) h.part hs _
    (standardDouble_geometric h a u p) (associatedClass_matching hs hρ he)
    (orbitRank_associated hs hρ he hz)
  simp only [geometricTest,testAction_class d hd hv,Bool.false_eq_true,ite_false,ite_true]
  rw [testedSource] at eq
  split <;> rename_i hb
  · simpa only [ite_eq_left hb,LinearMap.add_apply,LinearMap.id_apply,map_add] using eq
  simpa only [ite_eq_right hb,LinearMap.id_apply] using eq

/-- The entire geometric side, indexed by the actual determinant
and signature choices of (7.19)--(7.21). -/
def geometricSum (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
    (d : A.CoverData) (w : A.native.K → X →+ X) : ℂ ⊗[ℤ] SYD.Cycle :=
  ∑ i : Cases b xs, geometricTest h a u d w (memberSignature i) i.val.2

theorem geometricSum_read
    (hv : Cycle.Valid (shared A) (compact d.standard.line)
      (DualPart.momentDescent xs (q.1+q.2)) w)
    {z : SYD.Cycle}
    (hz : (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))).reads X z) :
    geometricSum h a u d w = doubleFactor b •
      ((1 : ℂ) ⊗ₜ[ℤ] inductionMap b.dual (kappa b xs.sum (q.1+q.2)) z) := by
  rw [← native_dimension h a] at hv hz ⊢
  rw [geometricSum,regroup_tests]
  refine (Finset.sum_congr rfl (fun p _ ↦ geometricTest_sum h a u d p hv hz)).trans ?_
  have e := signature_sum (source_realizes h a) (last_realizes h u)
    (native_good h a) h.part h.size h.star_even (native_signature h a u)
    (shared_classical A) (shared_covers d) hv hz
  rw [← Finset.sum_attach] at e
  exact e

end BMSZ.Homogeneous
