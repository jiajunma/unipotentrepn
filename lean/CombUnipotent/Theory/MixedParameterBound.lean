import CombUnipotent.Theory.MixedParameterCut

/-! # From the stable ideal on Harish-Chandra modules to the mixed smooth block -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Analysis.SectionTen Analysis.QuotientDual MeasureTheory Topology

variable {S : Stage} {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
  {u : Position C S s z}

/-- The bounded theorem is needed only for genuine irreducible
Casselman–Wallach representatives with the invariant central character.
On compact-finite vectors we ask only for annihilation by the stable
ideal, even when a chart uses one of its two factors. -/
def Bound (u : Position C S s z) (K : Set S.R) : Prop :=
  ∀ {a} (q : u.Regular a), u.BoundedClass q → T.Irr s z a →
    K ⊆ algebraicAnn S.native.K.subtype (u.action a) q.d

theorem dense {a} (q : u.Regular a) :
    algebraicAnn S.native.K.subtype (u.action a) q.d = annihilator q.d := by
  have := q.poly
  have := q.count
  have : CompactSpace S.native.K := S.native.compact
  have : SecondCountableTopology S.native.K :=
    IsInducing.subtypeVal.secondCountableTopology
  have hs : ∀ x, Continuous fun k : S.native.K ↦ u.action a (S.native.K.subtype k)⁻¹ x :=
    fun x ↦ (q.strong x).comp continuous_subtypeVal.inv
  exact q.derived.derived.smooth (dk := (Measure.haar (G := S.native.K)).inv)
    q.complete hs S.native.separates

variable {D : LocalData} [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  {P : Central.Parameters D S} {H : Type} [Group H] {B : P.F.Action H}

omit hPrimitive in
theorem cut (h : DualOrbit S.rows (root s)) (c : P.Chart B u)
    (A : P.Action) (m : Bound u P.ideal) : u.PrimitiveCut := by
  intro a q hb ha
  have hm := m q hb ha
  rw [dense q] at hm
  exact determines h c A q ha hb.genuine hm

variable {M : Models} (b : Catalog D M)
  (r : M.Registered) (f : Key → Bool) (k : Key)

abbrev stable :=
  (point b k (f k) (E := scope b r)).ideal

def StableBound := Bound (position b r f k) (stable b r f k)

omit hPrimitive in
theorem cut_of_stable (o : Second b r f k (scope b r))
    (m : StableBound b r f k) : (position b r f k).PrimitiveCut :=
  cut k.orbit (chart b r f k (E := scope b r) o)
    (adjoint b k (f k) (E := scope b r)) m

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem stable_of_frame (t : frame b k (f k) ∈ D.orbitFrames (stage b k (f k))) :
    StableBound b r f k := by
  intro a q hb ha
  rw [dense q,Position.PrimitiveCut.of_frame t q hb ha]
  by_cases he : Exceptional k.xs k.s
  · rw [oriented b k (f k) (E := scope b r) he]
    exact fun _ hx ↦ hx.1
  rw [ordinary b k (f k) (E := scope b r) he]

end BMSZ.Theory.MixedParameter
