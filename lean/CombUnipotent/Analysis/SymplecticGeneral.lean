import CombUnipotent.Analysis.SymplecticUniversalCover
import CombUnipotent.Analysis.SymplecticQuotient

/-! # The general joint estimate directly from Heisenberg covariance -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

universe v

/-- The given defining space, group projection and Cartan coordinates.
Both unsigned coordinates and the signed split D chamber are allowed. -/
structure Defining {G : Type*} [Group G] (S : Signature) (t : G → Coord S.rank) where
  V : Type v
  [add : AddCommGroup V]
  [scalar : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  space : ClassicalSpace V
  data : Coordinates space S t

attribute [instance] Defining.add Defining.scalar Defining.finite

variable {l : ℕ} {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {S T : Signature} {t : G → Coord S.rank} {r : H → Coord T.rank}

section
variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V}

omit [TopologicalSpace G] in
def Defining.ofMatrix (M : C.MatrixModel G) (S : Signature) (h : S.Fits C) :
    Defining S (M.coord S h) := ⟨V,C,Coordinates.ofMatrix M S h⟩

def Defining.ofProjection (M : C.MatrixModel G) (S : Signature) (h : S.Fits C) (π : H →* G)
    (u : H → Coord S.rank) (e : ∀ x, (fun i ↦ |u x i|) = M.coord S h (π x)) :
    Defining S u := ⟨V,C,Coordinates.project M S h π u e⟩

end

/-- A Schrödinger realization in a real adapted frame. This records
only the action on the finite-dimensional Heisenberg group. -/
structure DualPair (X : Defining S t) (Y : Defining T r) (A : Oscillator (G × H) l) where
  howe : X.space.IsHoweDual Y.space
  basis : Adapted (X.space.howeSpace Y.space howe) l
  implements : Implements basis X.data.rep Y.data.rep A

namespace DualPair
variable {X : Defining S t} {Y : Defining T r} {A : Oscillator (G × H) l}
  (D : DualPair X Y A) (h : T.kind = S.kind.dual)

def frames (D : DualPair X Y A) (h : T.kind = S.kind.dual) :
    Oscillator.CartanFrames (CompactFrame.K l) A S.copies S.zeroWeights T.zeroWeights
      (t ∘ Prod.fst) (r ∘ Prod.snd) :=
  cartanFrames X.data Y.data A h D.implements (CompactFrame.cover D.basis rfl)

include D h

theorem estimate :
    ∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound A.coeff p q (fun a ↦ Oscillator.rate S.copies S.zeroWeights T.zeroWeights
        (t a.1) (r a.2)) ∧
      ∀ a, Oscillator.rate S.copies S.zeroWeights T.zeroWeights (t a.1) (r a.2) ≤
        ‖A.vacuum a‖ :=
  Oscillator.lemma_6_8 (D.frames h)

theorem separated_iff :
    (∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound A.coeff p q (fun a ↦ Oscillator.separated S.copies S.zeroWeights T.zeroWeights
        (t a.1) (r a.2))) ↔ Oscillator.Uniform t ∨ Oscillator.Uniform r := by
  exact (Oscillator.printed_iff (D.frames h) (by rcases S.copies_cases with h|h <;> omega)).trans
    Oscillator.mixed_iff

end DualPair

end BMSZ.Analysis.Symplectic
