import CombUnipotent.Theory.MixedIntegralUnitarity

/-! # The graph of the actual integral realization in the quotient by isomorphism -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open GoodIntegral GoodTower GoodCoinvariant GoodParameter
open MixedParameter
namespace GoodSiegel

variable {G U : Type} [_root_.Group G] {P : Action G → Prop} {R : U → Action G → Prop}

/-- The relation includes the integral formula and can be evaluated on any
representative of the given group. We exhibit its graph on all classes. -/
def Classifies (P : Action G → Prop) (R : U → Action G → Prop) : Prop :=
  (∃ e : U ≃ Paper.Classes P, ∀ i Y (h : P Y),
    e i = Quotient.mk (Paper.iso _) ⟨Y,h⟩ ↔ R i Y) ∧
  ∀ i Y, R i Y → UnitaryLift.Unitarizable Y

namespace Classifies

variable (j : Classifies P R)
include j

theorem realizes {Y : Action G} (h : P Y) :
    (∃! i, R i Y) ∧ UnitaryLift.Unitarizable Y := by
  obtain ⟨⟨e,he⟩,f⟩ := j
  obtain ⟨i,hi⟩ := e.surjective (Quotient.mk (Paper.iso _) ⟨Y,h⟩)
  have v := (he i Y h).mp hi
  exact ⟨⟨i,v,fun k hk ↦ e.injective (((he k Y h).mpr hk).trans hi.symm)⟩,f i Y v⟩

theorem change {V : Type} (c : V ≃ U) : Classifies P (fun x ↦ R (c x)) := by
  obtain ⟨⟨e,he⟩,f⟩ := j
  exact ⟨⟨c.trans e,fun i ↦ he (c i)⟩,fun i ↦ f (c i)⟩

end Classifies

theorem induction_labels {k : Key} (h : Fits k.xs k.s k.z) :
    Induced k.orbit k.z = Paints k := ite_eq_left h

end GoodSiegel

end BMSZ.Theory
