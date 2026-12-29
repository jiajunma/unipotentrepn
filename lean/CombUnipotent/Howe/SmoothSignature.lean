import CombUnipotent.Howe.SmoothAtlas
import CombUnipotent.MYD.FixedFormCount
import CombUnipotent.Theory.ParameterValidity

/-!
# Actual standard covers at every signature

A tower is a total family on pairs of natural numbers. Its admissible
pairs below are exactly the signatures of the two indicated kinds.
The auxiliary value off that domain does not occur in any lift.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open Counting

variable {s : Kind} {z w : Signs}

theorem valid_of_parameter (h : Parameter.Valid s z) : Valid s z.1 z.2 := by
  obtain ⟨xs,hx,hz⟩ := h
  have hd := hz.dimension
  have he := hz.allowed
  have hp := hx.dualOrbit.size
  cases s <;> simp [Valid,root,DualPart.orbitDim,RowOK,oddFree,quaternionic,bothEven] at hd he hp ⊢ <;>
    first | exact he | omega

def signature (s : Kind) (z : Signs) : Signature :=
  if h : Valid s z.1 z.2 then ⟨s,z.1,z.2,h⟩ else ⟨.D,0,0,rfl⟩

abbrev groupAt (s : Kind) (z : Signs) := standardGroup (signature s z)

abbrev cover (s : Kind) (z : Signs) := standardGroup_cover (signature s z)

theorem group_signature (h : Valid s z.1 z.2) :
    (groupAt s z).sig = ⟨s,z.1,z.2,h⟩ := by
  rw [groupAt,standardGroup_sig,signature,dite_eq_left h]

def dual (s : Kind) (z w : Signs) : Prop :=
  Valid s z.1 z.2 ∧ Valid s.dual w.1 w.2

def pair (h : dual s z w) : SchrödingerPair (groupAt s z) (groupAt s.dual w) :=
  standardPair (signature s z) (signature s.dual w) (by
    rw [signature,dite_eq_left h.2,signature,dite_eq_left h.1])

abbrev Index : Type := Σ (s : Kind) (z : Signs), Label (groupAt s z).G

def tag (s : Kind) (z : Signs) (a : Label (groupAt s z).G) : Index := ⟨s,z,a⟩

theorem tag_injective (s : Kind) (z : Signs) : Function.Injective (tag s z) := by
  intro a b h
  cases h
  rfl

def atlas (s : Kind) (z : Signs) :=
  representatives (cover s z) (tag s z) (tag_injective s z)

end BMSZ.Howe.SmoothTower
