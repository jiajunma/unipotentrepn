import CombUnipotent.Homogeneous.DoubleRankTerms
import CombUnipotent.Theory.WavefrontEvery
import CombUnipotent.Analysis.NativeRallisDeckMarked

/-! # Evaluation of the full geometric sum on any good filtration -/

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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : A.G →* (E →L[ℂ] E)} {F : Layers A.V E}
variable (d : A.CoverData) {z : SYD.Cycle}

/-- A weak reading and genuineness imply validity of every good
symbol for the actual compact action. -/
theorem valid_of_actual (hg : InductionStep.Genuine A.native.defining π)
    (ha : (Weak.actual d ys).has π z)
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F) :
    Cycle.Valid (shared A) (compact d.standard.line) ys g.compact := by
  obtain ⟨v,hv,_⟩ := WavefrontRow.marked d ys ha
  have := hv.2.1.group
  have := hv.2.1.poly
  have := hv.2.1.separated
  obtain ⟨n,hn,_⟩ := WavefrontRow.read d ys ha g
  refine Cycle.valid_iff.mpr ⟨Polarized.graded_noetherian g,⟨n,hn⟩,?_⟩
  exact graded_extension g (Weak.real_shared d) hv.2.1 (A.native.paths_linear d.finite)
    (Weak.adjoint d hv.1) (Weak.factors d hg)

variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)

theorem geometricSum_actual (hg : InductionStep.Genuine A.native.defining π)
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has π z)
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F) :
    geometricSum h a u d g.compact = doubleFactor b •
      ((1 : ℂ) ⊗ₜ[ℤ] inductionMap b.dual (kappa b xs.sum (q.1+q.2)) z) :=
  geometricSum_read h a u d (valid_of_actual d hg ha g) (WavefrontRow.read d _ ha g)

/-- A marked assignment already enforces the genuine sign and
records the actual weak class. There is no multiplicity restriction. -/
theorem geometricSum_assigned [IsTopologicalAddGroup E]
    (c : CasselmanWallach d π) {v : _root_.ILS.MarkedCycle}
    (hv : (assignment d (DualPart.momentDescent xs (q.1+q.2))).has π v)
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F) :
    geometricSum h a u d g.compact =
      doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] InducedWeak b xs q v) :=
  geometricSum_actual d h a u (Deck.genuine_of_class d c hv) (Weak.forgets d _ hv) g

end BMSZ.Homogeneous
