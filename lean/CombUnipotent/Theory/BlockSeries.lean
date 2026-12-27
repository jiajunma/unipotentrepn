import CombUnipotent.Theory.BlockRelabel
import CombUnipotent.Theory.DistributionTransport

/-! # Obtain composition series in the ordinary block from smooth finite length -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
open Langlands (pull)
namespace CharacterSpace
variable {D : LocalData} [LocalAssumptions D] {T : Tower} {s : Kind} {z : Signs}
    {G : Type} [Group G] {A : CharacterSpace G} {I : Type} {b : A.Block I}
    {X Y : Action G} {f : G →* T.G s z} {u : Action (T.G s z)} {J : Set I} {a : T.A}


/-- The full infinitesimal block in the given smooth category, before
the nilpotent support bound. Use actual objects even for the special
orthogonal subgroup, where there is no choice of an oscillator tower. -/
structure Block.Chart (D : LocalData) (b : A.Block I) where
  finite : A.category ∈ D.smoothCategories
  objects : Set (Action G)
  cw : objects ⊆ A.cw
  exact : ∀ {U V W : Action G}, ShortExact U V W → V ∈ objects → U ∈ objects ∧ W ∈ objects
  label : ∀ V ∈ objects, V.Simple → ∃ i, Nonempty (Action.Match V (b.π i))

namespace Block.Chart
variable (c : b.Chart D)

theorem filtration (hx : X ∈ c.objects) : ∃ w, A.Filtration b.π X w := by
  have h := LocalAssumptions.smoothFinite _ c.finite X (c.cw hx)
  refine GoodCoinvariant.Length.rec (C := A.category)
    (motive := fun V _ ↦ V ∈ c.objects → ∃ w, A.Filtration b.π V w)
    ?_ ?_ h hx
  · exact fun {_} hz hv ↦ ⟨_,.zero (c.cw hv) hz⟩
  · intro U V W _ _ _ e hs _ ih hx
    obtain ⟨hu,hw⟩ := c.exact e hx
    obtain ⟨i,⟨j⟩⟩ := c.label W hw hs
    obtain ⟨_,h⟩ := ih hu
    exact ⟨_,.step i h (c.cw hx) (b.member i) (e.across (.refl _) j)⟩

end Block.Chart
end CharacterSpace

end BMSZ.Theory
