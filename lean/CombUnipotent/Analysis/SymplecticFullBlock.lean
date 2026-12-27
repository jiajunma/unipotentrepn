import CombUnipotent.Analysis.SymplecticFullPresentation

/-! # The k−2 source indexed by the original oscillator pairs -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {I : Type*} [Fintype I] {H : I → Type*} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] {l m n : I → ℕ}
  {G L Y : Type*} [Group G] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace Y]
  {B : ∀ i, Oscillator (H i × G) (l i)} {C : ∀ i, Oscillator (Y × H i) (m i)}
  {O : ∀ i, Oscillator (L × H i) (n i)} {j : G →* L} {ι : Y →* L}

namespace Two
attribute [local instance] model_poly CompletedTensor.polynormable

open StarExact StarExact.IntegralTests Heisenberg.TensorIdentification

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  (π : G →* (E →L[ℂ] E))
  (hs : ∀ i, ∃ X, Splits X (O i) (B i) (C i) j ι)

def fullBlock (O : ∀ i, Oscillator (L × H i) (n i)) :=
  piAct (fun i ↦ trivialAction (O i))

omit [Fintype I] in
include hs in
theorem block_commutes (k : Y) (g : G) (w : ∀ i, Full (source (O i))) :
    fullBlock O (ι k) (fullBlock O (j g) w) = fullBlock O (j g) (fullBlock O (ι k) w) := by
  funext i
  obtain ⟨_,h⟩ := hs i
  obtain ⟨e,he,he'⟩ := full_presentation h
  apply e.injective
  change e (trivialAction (O i) (ι k) (trivialAction (O i) (j g) (w i))) =
    e (trivialAction (O i) (j g) (trivialAction (O i) (ι k) (w i)))
  rw [he,he',he,he']
  exact small_commutes _ _ _ (reversed (B i)) _ (commutes (C i) k) _ _

abbrev iteratedFull {H : Type*} [Group H] [TopologicalSpace H] {l m : ℕ}
    (B : Oscillator (H × G) l) (C : Oscillator (Y × H) m) :=
  Full (StarExact.diagonal (first π (source B) (target B).act (reversed B)) (source C))

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem iterated_action {H : Type*} [Group H] [TopologicalSpace H] {l m : ℕ}
    (B : Oscillator (H × G) l) (C : Oscillator (Y × H) m) (k : Y) (z : iteratedFull π B C) :
    full C (full B π) k z = second (first π (source B) (target B).act (reversed B))
      (source C) ((target C).act k) (commutes C k) z := by
  rfl

end Two
end BMSZ.Analysis.Symplectic
