import CombUnipotent.Analysis.SymplecticFullSplit
import CombUnipotent.Analysis.StarCompactExchange

/-! # Equivariant presentation of every k−2 source -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}

namespace Two
attribute [local instance] model_poly CompletedTensor.polynormable

open StarExact Heisenberg.TensorIdentification CompletedTensor
variable {X : Product l m ≃L[ℂ] Model n} {j : G →* L} {ι : Y →* L}
  (h : Splits X O B C j ι)

include h in
theorem full_presentation :
    ∃ e : Full (source O) ≃L[ℂ] Full (StarExact.diagonal (target B).act (source C)),
      (∀ g w, e (trivialAction O (j g) w) =
        small (source B) (target B).act (source C) (reversed B) g (e w)) ∧
      ∀ k w, e (trivialAction O (ι k) w) =
        second (target B).act (source C) ((target C).act k) (commutes C k) (e w) := by
  obtain ⟨e,he⟩ := full_congr X (split_source h)
  refine ⟨e,?_,?_⟩
  · intro g w
    obtain ⟨v,rfl⟩ := (relations (source O)).mkQ_surjective w
    obtain ⟨z,rfl⟩ := X.surjective v
    change e (proj (source O) ((target O).act (j g) (X z))) =
      small _ _ _ _ g (e (proj (source O) (X z)))
    rw [← split_left h,he,he]
    rfl
  · intro k w
    obtain ⟨v,rfl⟩ := (relations (source O)).mkQ_surjective w
    obtain ⟨z,rfl⟩ := X.surjective v
    change e (proj (source O) ((target O).act (ι k) (X z))) =
      second (target B).act (source C) ((target C).act k) (commutes C k)
        (e (proj (source O) (X z)))
    rw [← split_right h,he,he]
    rfl

end Two
end BMSZ.Analysis.Symplectic
