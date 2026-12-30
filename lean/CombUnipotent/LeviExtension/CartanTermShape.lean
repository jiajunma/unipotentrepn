import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The diagram and shape facts give the required columns -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial
open ClassicalSpace.PolarOrbit SYD BMSZ.Analysis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
    {s : Kind} {E : SYD} {D : ILS} {c p : Signs}
    {J Λ : Type} [Fintype J] [Fintype Λ] {m : SYD.Cycle}

/-- The diagram and shape facts give the required columns. -/
theorem cartan_term_shape
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
    {s : Kind} {E : SYD} {D : ILS} {c : Signs}
    (hp : Permitted s k E) (ha : c ∈ choices s k E) (ht : T ∈ C.p)
    (hn : IsNilpotent T) (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c)) :
    HasColumns T (induceComplex s k (cols E)) := by
  have hc := Infinitesimal.diagram_columns ht hn hf
  have hm := (hp.term_spec ha).2.2
  have hs : HasShape (term s k E c) (induceComplex s k (cols E)) := by
    rw [← hm]
    exact fun _ ↦ rfl
  exact hc.change (Augmentation.same_shape he hs)

end BMSZ.Theory.LeviExtension.Effective
