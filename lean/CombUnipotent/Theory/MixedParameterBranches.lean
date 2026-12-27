import CombUnipotent.Theory.MixedParameterRegular

/-! # Both Pfaffian signs on the same real form -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)
  (r : M.Registered D) (f : Key → Bool) (k : Key)

def opposite (f : Key → Bool) : Key → Bool := fun i ↦ !(f i)

theorem opposite_group : (position b r (opposite f) k).group = (position b r f k).group := by
  rw [same_group,same_group]

variable {E : LocalData} [LocalAssumptions E]
  (h : E.enveloping (stage b k (f k)).R)

/-- The stable ideal is independent of the choice of extension
of the invariant infinitesimal character. -/
theorem invariant :
    (point b k (opposite f k) (E := E) h).ideal = (point b k (f k) h).ideal := by
  let d : TypeAPacket.Duflo (model b k).R := LocalAssumptions.duflo _ h
  change (model b k).F.core d (character b k (!(f k))) =
    (model b k).F.core d (character b k (f k))
  rw [flip_character]
  unfold Central.Extension.core
  rw [(model b k).F.twice,inf_comm]

/-- Only the second branch of a positive very even quaternionic
parameter needs a separate counting model. -/
def Second (E : LocalData) : Prop := Exceptional k.xs k.s →
  Connected E ((charts b r (opposite f)).Unip k.xs k.s k.z) k.xs k.s k.z .II

theorem chart (o : Second b r f k E) :
    (point b k (f k) h).Chart (action (model b k).F) (position b r f k) where
  ordinary hn := ⟨_,ordinary b k (f k) h hn,maximal b k (f k) h⟩
  oriented he := by
    let P := point b k (f k) h
    refine ⟨⟨_,oriented b k (f k) h he,TypeAPacket.maximal_spec P.duflo P.χ⟩,ideal b k
      (opposite f k),charts b r (opposite f),position b r (opposite f) k,?_,?_,o he⟩
    · change Exceptional k.xs k.s at he
      rw [ideal,ite_eq_left he,opposite,flip_character]
      exact TypeAPacket.maximal_spec P.duflo (P.F.other P.χ)
    · intro x
      exact DFunLike.congr_fun (opposite_group b r f k) x

end BMSZ.Theory.MixedParameter
