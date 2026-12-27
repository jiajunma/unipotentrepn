import CombUnipotent.Cartans.ModelRows

/-! # Matching Cartan parameters and their stabilizer signs before taking characters -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H Z : Type} [Group G] [Group H] {j : G → H}
  {U : Z → Row G} {R : Row H}

/-- A matching of parameters for one set of discrete Cartan data.
Corresponding points have the same stabilizer signs. No trace or
multiplicity is specified. -/
structure CosetMatch (j : G → H) (U : Z → Row G) (R : Row H) where
  equiv : (Σ z, (U z).line.Points) ≃ R.line.Points
  action (z : Z) (x : (U z).line.Points) (g : G) :
    equiv ⟨z,(U z).line.move ((U z).incl g) x⟩ =
      R.line.move (R.incl (j g)) (equiv ⟨z,x⟩)
  sign (z : Z) (x : (U z).line.Points) (g : G) (a : (U z).line.K) (b : R.line.K) :
    (U z).line.Returns x ((U z).incl g) a →
    R.line.Returns (equiv ⟨z,x⟩) (R.incl (j g)) b →
      (U z).line.sign a = R.line.sign b

namespace CosetMatch
variable (E : CosetMatch j U R)

theorem fixed (z : Z) (x : (U z).line.Points) (g : G) :
    (U z).line.move ((U z).incl g) x = x ↔
      R.line.move (R.incl (j g)) (E.equiv ⟨z,x⟩) = E.equiv ⟨z,x⟩ := by
  rw [← E.action,E.equiv.injective.eq_iff]
  exact ⟨fun h ↦ by rw [h],fun h ↦ eq_of_heq (Sigma.mk.inj h).2⟩

theorem local_eq (z : Z) (x : (U z).line.Points) (g : G) :
    (U z).line.weight x ((U z).incl g) =
      R.line.weight (E.equiv ⟨z,x⟩) (R.incl (j g)) := by
  by_cases hh : (U z).line.move ((U z).incl g) x = x
  · obtain ⟨a,ha⟩ := ((U z).line.fixed _ _).mp hh
    obtain ⟨b,hb⟩ := (R.line.fixed _ _).mp ((E.fixed z x g).mp hh)
    rw [(U z).line.weight_fixed ha,R.line.weight_fixed hb]
    exact E.sign z x g a b ha hb
  · rw [(U z).line.weight_moved hh,
      R.line.weight_moved (mt (E.fixed z x g).mpr hh)]

include E in
theorem trace_eq [Fintype Z] (g : G) : (∑ z, (U z).trace g) = R.trace (j g) := by
  let (z : Z) : Fintype (U z).line.Points := Fintype.ofFinite _
  let : Fintype R.line.Points := Fintype.ofFinite _
  simp only [Row.trace,Line.fixed_formula]
  rw [← Equiv.sum_comp E.equiv,Fintype.sum_sigma]
  exact sum_congr rfl fun z _ ↦ sum_congr rfl fun x _ ↦ E.local_eq z x g

end CosetMatch

def Matched (j : G → H) (U : Z → Row G) : Option (Row H) → Prop
  | none => IsEmpty Z
  | some R => Nonempty (CosetMatch j U R)

theorem Matched.trace [Fintype Z] {B : Option (Row H)} (h : Matched j U B) (g : G) :
    (∑ z, (U z).trace g) = rowTrace B (j g) := by
  cases B with
  | none =>
    have : IsEmpty Z := h
    simp [rowTrace]
  | some R =>
    obtain ⟨E⟩ := h
    exact E.trace_eq g

end BMSZ.Counting.Cartans
