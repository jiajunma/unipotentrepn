import CombUnipotent.Theory.MixedParameterBoundary

/-! # The predicate of (2.2) before any choice of orientation -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Analysis.SectionTen InducedUnitary

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (k : Key)

/-- There is no sign or system of representatives in the ideal of (2.2). -/
def core : TwoSidedIdeal (model b k).R :=
  (model b k).F.core (LocalAssumptions.duflo _ (model b k).registered) (neutral b k)

def pull (X : Action (M.G k.s k.z)) :=
  (operators X).comp (model b k).chart.toMonoidHom

/-- A condition on arbitrary actions of the original real group. -/
def intrinsic (X : Action (M.G k.s k.z)) : Prop :=
  X ∈ (M.atlas k.s k.z).cw ∧ X.Simple ∧ Genuine (model b k).base.native.defining (pull b k X) ∧
    ∃ d : (model b k).R →ₐ[ℂ] Module.End ℂ X.V,
      Compatible (model b k).dirs (pull b k X) d ∧ ∀ t ∈ core b k, ∀ v, d t v = 0

variable (r : M.Registered D) (f : Key → Bool)

theorem stable_eq : stable b r f k = core b k := by
  let d : TypeAPacket.Duflo (model b k).R := LocalAssumptions.duflo _ (model b k).registered
  change (model b k).F.core d (character b k (f k)) = (model b k).F.core d (neutral b k)
  unfold character
  split
  · unfold Central.Extension.core
    rw [(model b k).F.twice,inf_comm]
  rfl

theorem pull_eq (X : Action (M.G k.s k.z)) :
    (position b r f k).pull X = pull b k X := by
  unfold Position.pull pull
  rw [same_group]
  rfl

theorem special_eq : special b r f k = intrinsic b k := by
  funext X
  change (_ ∧ _ ∧ Genuine (model b k).base.native.defining ((position b r f k).pull X) ∧
    (∃ d : (model b k).R →ₐ[ℂ] Module.End ℂ X.V,
      Compatible (model b k).dirs ((position b r f k).pull X) d ∧
        ∀ t ∈ stable b r f k, ∀ v, d t v = 0)) = _
  rw [pull_eq,stable_eq]
  rfl

end BMSZ.Theory.MixedParameter
