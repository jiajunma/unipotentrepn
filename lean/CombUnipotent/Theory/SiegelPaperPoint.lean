import CombUnipotent.Theory.SiegelRowTheorem

/-! # A single half-neutral element and full-group ideal for every real form -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace GoodSiegel

open InducedUnitary (operators)

variable {D : LocalData} [LocalAssumptions D] {M : Models}
   (b : Catalog D M) {xs : DualPart} {s : Kind} {z : Signs}
   (q : DualOrbit xs (root s)) (hz : Counting.Form xs s z)

include q hz in
theorem valid : Parameter.Valid s z := by
  by_cases h : OrbitInput xs (root s)
  · exact ⟨xs,h,hz⟩
  exact (⟨xs,s,z,q,hz,h⟩ : MixedParameter.Key).valid

abbrev group := b s z (valid q hz)

omit [LocalAssumptions D] in
theorem size : (Center.point (Neutral.values xs)).length =
    (group b q hz).base.sig.dim / 2 := by
  by_cases h : OrbitInput xs (root s)
  · exact b.rank ⟨xs,s,z,h,hz⟩
  exact MixedParameter.rank b ⟨xs,s,z,q,hz,h⟩

def evaluation : TypeAPacket.Character (group b q hz).R :=
  (group b q hz).hc (Center.point (Neutral.values xs)) (size b q hz)

def ideal : TwoSidedIdeal (group b q hz).R :=
  (group b q hz).F.core (group b q hz).duflo (evaluation b q hz)

omit [LocalAssumptions D] in
/-- It is the unique maximal proper stable ideal over the restriction
of the half-neutral character to the invariant center. -/
theorem maximal {H : Type} [_root_.Group H] (A : (group b q hz).F.Action H)
    (I : TwoSidedIdeal (group b q hz).R) :
    Maximal (A.Admissible (evaluation b q hz)) I ↔ I = ideal b q hz :=
  A.maximal_iff (group b q hz).duflo (evaluation b q hz) I

def action (Y : Action (M.G s z)) :=
  (operators Y).comp (group b q hz).chart.toMonoidHom

/-- JAMS (2.2), with the same full stable ideal for all parities.
The predicate depends on neither a particular flag nor an orientation. -/
def Special (Y : Action (M.G s z)) : Prop :=
  Y ∈ (M.atlas s z).cw ∧ Y.Simple ∧ Genuine (group b q hz).base.native.defining (action b q hz Y) ∧
    ∃ d : (group b q hz).R →ₐ[ℂ] Module.End ℂ Y.V,
      InductionStep.Compatible (group b q hz).dirs (action b q hz Y) d ∧
        ∀ x ∈ ideal b q hz, ∀ y, d x y = 0

omit [LocalAssumptions D] in
theorem good_ideal (k : Parameter) :
    (ideal b k.orbit.dualOrbit k.form : Set (group b k.orbit.dualOrbit k.form).R) = (b.stage k).ideal := by
  have he := GoodParameter.singular (b.point k (E := D)) (b.input k)
  exact congrArg (fun I : TwoSidedIdeal (b.stage k).R ↦ (I : Set (b.stage k).R)) he

omit [LocalAssumptions D] in
theorem good_special (r : M.Registered) (k : Parameter) :
    b.Special r k = Special b k.orbit.dualOrbit k.form := by
  have hg : (b.position k r).group = (b.realForm k).chart := b.sameGroup r k 0
  unfold Catalog.Special Paper.Special Position.pull Special
  rw [hg,← good_ideal]
  rfl

omit [LocalAssumptions D] in
theorem mixed_special (k : MixedParameter.Key) :
    MixedParameter.intrinsic b k = Special b k.orbit k.form := rfl

end GoodSiegel

end BMSZ.Theory
