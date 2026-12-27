import CombUnipotent.Analysis.CartanJacobianSectionAngular

/-!
# A radial formula for the defining matrix coordinate

The hypotheses on angular coordinates are independent of the radial
parameter. The derivative on the missing set only involves the same
forward product that is used on the regular set.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed.Angular

open RootDensity Real ClassicalSpace Set MeasureTheory

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (A : H.Angular M X)

/-- Matrix realization of the angular and root directions. -/
structure Data (B : Type*) [NormedRing B] [NormedAlgebra ℝ B] where
  m : ℕ
  factors : Factors R m A.domain A.param B
  left : Measurable (fun u ↦ (A.left u : G))
  right : Measurable (fun u ↦ (A.right u : G))
  boundary : volume (closure A.U \ A.U) = 0
  continuous : Continuous factors.A
  regular : ∀ x ∈ A.U, (factors.A x).det ≠ 0
  singular : DifferentiableOn ℝ (factors.ρ ∘ A.param) (closure A.U ×ˢ ordered R)

variable {A} (D : Data A B) (hf : R.Fits C) (hn : M.Native) (hd : H.Decomposes M)

def geometry [MeasurableMul₂ G] : Geometry R (M.coord R hf) X B := by
  have hm : Measurable A.param :=
    ((D.left.comp measurable_fst).mul
      ((H.continuous M hn).measurable.comp measurable_snd)).mul (D.right.comp measurable_fst)
  refine { S := (A.parameters hf hn hd).sectionData hm
           m := D.m
           F := D.factors
           singular := D.singular.mono sdiff_subset
           region := ordered R
           angles := A.U
           subset := ordered_subset R
           meas := (ordered_closed R).measurableSet
           angleMeas := A.op.measurableSet
           compact := A.compact
           angular := D.continuous
           nonsingular := D.regular
           domain := rfl
           nonempty := A.ne.prod (regular_nonempty R)
           seams := ⟨_,D.boundary,?_⟩
           coord := fun _ hx ↦ A.coord hf hx.2.1 }
  change (closure A.U ×ˢ ordered R) \ A.domain ⊆ _
  intro x hx
  by_cases h : x.2 ∈ walls R
  · exact .inr ⟨mem_univ _,h⟩
  · exact .inl ⟨⟨hx.1.1,fun hy ↦ hx.2 ⟨hy,hx.1.2,h⟩⟩,mem_univ _⟩

variable [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [FiniteDimensional ℝ B]

def formula (dg : Measure G) [dg.IsHaarMeasure] : Symplectic.Formula R (M.coord R hf) dg := by
  let I := Fin (Module.finrank ℂ V)
  have : SecondCountableTopology (Matrix I I ℂ) := by
    change SecondCountableTopology (I → I → ℂ)
    infer_instance
  have : SigmaCompactSpace (Matrix I I ℂ) := by
    change SigmaCompactSpace (I → I → ℂ)
    infer_instance
  have : SecondCountableTopology G := hn.secondCountableTopology
  have : SigmaCompactSpace G := hn.embedding.sigmaCompactSpace
  exact (geometry D hf hn hd).formula dg (A.parameters hf hn hd).missing (hn.continuous_coord R hf).measurable

end BMSZ.Analysis.Polar.Seed.Angular
