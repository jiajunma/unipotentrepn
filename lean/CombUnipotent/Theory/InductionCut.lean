import CombUnipotent.Theory.FullPacket

/-! # Read the annihilator condition from a bounded smooth class with the prescribed infinitesimal character -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.QuotientDual Topology

variable {S : Stage} {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
  {a b c : T.A} {u : Position C S s z}

namespace Position
variable (u : Position C S s z)

/-- Put a class representative in the coordinates of the stage. -/
def action (a : T.A) :
    S.G →* ((T.rep s z a).V →L[ℂ] (T.rep s z a).V) where
  toFun g := ⟨(T.rep s z a).act (u.group g),(T.rep s z a).cont _⟩
  map_one' := by
    ext x
    change (T.rep s z a).act (u.group 1) x = x
    rw [map_one,map_one]
    rfl
  map_mul' := by
    intro g h
    ext x
    change (T.rep s z a).act (u.group (g*h)) x = _
    rw [map_mul,map_mul]
    rfl

/-- Fréchet topology and the differentiated action on the chosen
representative, independent of any associated variety bound. -/
structure Regular (a : T.A) where
  [poly : PolynormableSpace ℂ (T.rep s z a).V]
  [count : FirstCountableTopology (T.rep s z a).V]
  complete : @CompleteSpace (T.rep s z a).V (IsTopologicalAddGroup.rightUniformSpace _)
  strong : ∀ x, Continuous fun g ↦ u.action a g x
  d : S.R →ₐ[ℂ] Module.End ℂ (T.rep s z a).V
  derived : Compatible S.dirs (u.action a) d

/-- Three tests on the ambient representation. The last condition
says that it lies in the category bounded by the orbit. -/
structure BoundedClass {a : T.A} (q : u.Regular a) : Prop where
  genuine : Genuine S.native.defining (u.action a)
  central : Infinitesimal q.d S.center.incl (S.center.character S.rows)
  bounded : ∃ v, S.cycles.has (u.action a) v

variable {u}

def Regular.smooth (q : u.Regular a) : Smooth S where
  E := (T.rep s z a).V
  poly := q.poly
  count := q.count
  π := u.action a
  strong := q.strong
  d := q.d
  compat := q.derived

theorem Regular.presents (q : u.Regular a) (ha : a ∈ T.cw s z) : C.Presents q.smooth a :=
  u.presents.mpr ⟨ha,ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩

theorem simple (h : T.Irr s z a) :
    Analysis.Positive.Irreducible (fun g ↦ (u.action a g).toLinearMap) := by
  intro W hc hw
  apply h.2.2 W hc
  intro g x hx
  obtain ⟨k,rfl⟩ := u.group.surjective g
  exact hw k x hx

variable {D : LocalData} [hPrimitive : Fact (LocalData.PrimitiveOn D)]

theorem BoundedClass.belongs {q : u.Regular a} (h : u.BoundedClass q)
    {r : OrbitFrame S} (hr : r ∈ D.orbitFrames S) (ha : T.Irr s z a) :
    C.Belongs S.rows s z a := by
  have := q.poly
  have := q.count
  have : CompactSpace S.native.K := S.native.compact
  have : SecondCountableTopology S.native.K :=
    IsInducing.subtypeVal.secondCountableTopology
  have hs : ∀ x, Continuous fun k : S.native.K ↦ u.action a (S.native.K.subtype k)⁻¹ x :=
    fun x ↦ (q.strong x).comp continuous_subtypeVal.inv
  have hi := (hPrimitive.out r hr).bk q.smooth q.complete h.genuine
    h.bounded ha.2.1 (simple (u := u) ha) h.central
  change algebraicAnn S.native.K.subtype (u.action a) q.d = S.ideal at hi
  rw [q.derived.derived.smooth (dk := (Measure.haar (G := S.native.K)).inv)
    q.complete hs S.native.separates] at hi
  exact ⟨S,q.smooth,rfl,u.kind,u.sign,q.presents ha.1,ha.2.1,simple (u := u) ha,h.genuine,hi⟩

end Position

end BMSZ.Theory
