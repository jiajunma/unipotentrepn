import CombUnipotent.Theory.MixedParameterIntrinsic

/-! # Literal local tests on a single real form -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Analysis.SectionTen

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (k : Key)

/-- At a fixed key the oriented labels are specified by the
differentiated action, independently of choices at all other keys. -/
def test (flip : Bool) (x : M.A) : Prop :=
  let X := M.rep k.s k.z x
  x ∈ M.valid k.s k.z ∧ X.Simple ∧ Genuine (model b k).base.native.defining (pull b k X) ∧
    ∃ d : (model b k).R →ₐ[ℂ] Module.End ℂ X.V,
      Compatible (model b k).dirs (pull b k X) d ∧ annihilator d = ideal b k flip

abbrev Fibre (flip : Bool) := {x : M.A // test b k flip x}

variable (r : M.Registered D) (f : Key → Bool)

theorem action_eq (x : M.A) :
    (position b r f k).action x = pull b k (M.rep k.s k.z x) :=
  pull_eq b k r f _

variable (a : SmoothCategory (M.representatives r.stable) (b.charts r))

include a in
theorem test_iff (x : M.A) :
    (charts b r f).Belongs k.xs k.s k.z x ↔ test b k (f k) x := by
  have hd := (category b r f a).differentiated (position b r f k)
  unfold test
  dsimp only
  rw [← action_eq b k r f]
  constructor
  · intro h
    obtain ⟨q⟩ := hd x h.irr.1
    obtain ⟨⟨hx,hs⟩,hg,hi⟩ := q.identified h
    exact ⟨hx,hs,hg,q.d,q.derived,hi⟩
  rintro ⟨hx,hs,hg,d,hd',he⟩
  obtain ⟨q⟩ := hd x hx
  have := q.poly
  have : SeparatingDual ℂ ((M.tower r.stable).rep k.s k.z x).V := Analysis.SectionTen.Moment.separating
  apply q.belongs_iff.mpr
  exact ⟨⟨hx,hs⟩,hg,by rw [q.derived.unique hd']; exact he⟩

def fibre : (charts b r f).Unip k.xs k.s k.z ≃ Fibre b k (f k) :=
  Equiv.subtypeEquivRight (test_iff b k r f a)

theorem fibre_val (x : (charts b r f).Unip k.xs k.s k.z) : (fibre b k r f a x).val = x.val :=
  rfl

end BMSZ.Theory.MixedParameter
