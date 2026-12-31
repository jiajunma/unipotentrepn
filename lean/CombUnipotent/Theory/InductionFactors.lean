import CombUnipotent.Theory.InductionParts
import CombUnipotent.Theory.PrimitiveAction

/-! # Obtain the packet support and the cycle expansion from the three tests -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {S : Stage} {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
  {a b c : T.A} {u : Position C S s z}

open PacketWeight Analysis.SectionTen

namespace Position

/-- Only test irreducible representatives in the smooth category of
this position. Each representative carries its own boundedness test. -/
def PrimitiveCut (u : Position C S s z) : Prop :=
  ∀ {a} (q : u.Regular a), u.BoundedClass q → T.Irr s z a → annihilator q.d = S.ideal

theorem PrimitiveCut.of_frame {D : LocalData}
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] {r : OrbitFrame S}
    (hr : r ∈ D.orbitFrames S) : u.PrimitiveCut :=
  fun q h hi ↦ (q.belongs_iff.mp (h.belongs hr hi)).2.2

/-- The ambient smooth category at a valid signature. The series comes from
the quotient tower before imposing the infinitesimal and orbit conditions. -/
structure SmoothBlock (u : Position C S s z) where
  tests : OrbitFrame S
  cut : u.PrimitiveCut
  reg : ∀ a, a ∈ T.cw s z → u.Regular a
  tower : T.FromPairs
  valid : GoodParameter.Parameter.Valid s z

variable {D : LocalData} [hPrimitive : Fact (LocalData.PrimitiveOn D)] (j : SmoothBlock u)

def SmoothBlock.of_frame (r : OrbitFrame S) (hr : r ∈ D.orbitFrames S)
    (reg : ∀ a, a ∈ T.cw s z → u.Regular a) (tower : T.FromPairs)
    (v : GoodParameter.Parameter.Valid s z) : SmoothBlock u :=
  ⟨r,PrimitiveCut.of_frame (u := u) hr,reg,tower,v⟩

/-- Cut the composition series of a smooth representative by the
primitive ideal. Coefficients are computed in the ambient category.
The associated cycle formula uses the very same multiplicities. -/
theorem SmoothBlock.factors (ha : a ∈ T.cw s z)
    (hb : u.BoundedClass (j.reg a ha)) :
    ∃ w : C.Unip S.rows s z →₀ ℕ,
      T.Factors s z (T.rep s z a) (Finsupp.mapDomain Subtype.val w) ∧
      C.ac S.rows s z a = w.sum (fun x n ↦ n • C.ac S.rows s z x.val) := by
  have ser := j.tower.series s z j.valid a ha
  induction ser with
  | zero hx =>
    obtain ⟨v,hv⟩ := hb.bounded
    refine ⟨0,by simpa using Tower.Factors.zero (X := T.rep s z _) (s := s) (z := z) hx,?_⟩
    rw [u.ac_read (j.reg _ ha) ha hv,S.cycles.zero hv,Finsupp.sum_zero_index]
  | @step x y t hx hy ht e hs _ ih =>
    obtain ⟨hu,hv⟩ := u.parts e (j.reg _ hx) (j.reg _ hy) (j.reg _ ht) hb
    obtain ⟨w,hw,hr⟩ := ih hx hu
    have hi : T.Irr s z t := ⟨ht,hs⟩
    let r : C.Unip S.rows s z :=
      ⟨t,(j.reg _ ht).belongs_iff.mpr ⟨hi,hv.genuine,j.cut _ hv hi⟩⟩
    refine ⟨atom r + w,?_,?_⟩
    · rw [Finsupp.mapDomain_add,atom,Finsupp.mapDomain_single]
      exact Tower.Factors.step t hi e hw
    · rw [u.class_add e (j.reg _ hx) (j.reg _ hy) (j.reg _ ht) hx hy ht hb,hr,
        Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul])]
      rw [atom,Finsupp.sum_single_index (by simp),one_smul,add_comm]

end Position

end BMSZ.Theory
