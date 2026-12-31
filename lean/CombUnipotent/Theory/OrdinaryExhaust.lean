import CombUnipotent.Theory.OrdinarySeries

/-! # Ordinary Theorem 3.16 with intrinsic packet membership and unitarity -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS

variable {T : Tower} {C : Charts T} {xs : DualPart} {s : Kind} {z : Signs}

namespace Charts

/-- The assertion of Theorem 2.1 at one fixed signature and orbit. -/
def Unitarity (C : Charts T) (xs : DualPart) (s : Kind) (z : Signs) : Prop :=
  ∀ a : C.Unip xs s z, UnitaryLift.Unitarizable (T.rep s z a.val)

/-- Theorem 3.16 and the cycle formula at a fixed real form, with
the construction map and its predicted cycles kept in the conclusion. -/
structure Classification (C : Charts T) (xs : DualPart) (s : Kind) (z : Signs)
    (f : Labels xs s z → C.Unip xs s z) (v : Labels xs s z → MarkedCycle) : Prop where
  bijective : Function.Bijective f
  cardinal : Construction.count? xs s z = some (Nat.card (C.Unip xs s z))
  output : ∀ t, C.Entry xs s z (f t).val (v t)
  unitary : C.Unitarity xs s z

theorem classify {f : Labels xs s z → C.Unip xs s z} {v : Labels xs s z → MarkedCycle}
    (he : Function.Bijective f ∧ Construction.count? xs s z = some (Nat.card (C.Unip xs s z)))
    (hf : ∀ t, C.Entry xs s z (f t).val (v t)) : C.Classification xs s z f v := by
  refine ⟨he.1,he.2,hf,?_⟩
  intro a
  obtain ⟨t,rfl⟩ := he.1.surjective a
  exact (hf t).unitary

end Charts

namespace OrdinarySeries
variable {M : LiftPlan} {r : Recursion T} (m : OrdinarySeries M C r)
  (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs)

def prediction (t : Labels xs s z) : MarkedCycle :=
  (nodeEquiv h hr z t.1).val.cycle (t.2.castLE (twists_le xs s))

include m in
theorem entry_at (t : Labels xs s z) :
    C.Entry xs s z (r.parameter h hr z t) (prediction h hr z t) := by
  let p := nodeEquiv h hr z t.1
  have he : (t.2.castLE (twists_le xs s)).val < twists xs p.val.kind := by
    rw [p.property.1]
    exact t.2.isLt
  have hE := m.entry p.val _ he
  change C.Entry xs p.val.kind p.val.sign (r.parameter h hr z t) (prediction h hr z t) at hE
  rwa [p.property.1,p.property.2] at hE

def lift (t : Labels xs s z) : C.Unip xs s z :=
  ⟨r.parameter h hr z t,(m.entry_at h hr z t).belongs⟩

theorem formula (t : Labels xs s z) : (m.lift h hr z t).val = r.parameter h hr z t := rfl

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

theorem theorem_3_16 (hs : T.SourceUnique) (a : Full D (C.Unip xs s z) xs s z) :
    C.Classification xs s z (m.lift h hr z) (prediction h hr z) :=
  Charts.classify
    (r.exhaust hs m.cycles a h hr (m.lift h hr z) Subtype.val (m.formula h hr z))
    (m.entry_at h hr z)

end OrdinarySeries

end BMSZ.Theory
