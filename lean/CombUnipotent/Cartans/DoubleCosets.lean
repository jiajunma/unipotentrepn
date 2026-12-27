import CombUnipotent.Cartans.DoubleCoset
import CombUnipotent.Cartans.CosetMatch

/-! # Restriction via signed double cosets with explicit representatives -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H Z : Type} [Group G] [Group H]

/-- Representatives of the double cosets, with the intersection and its sign
specified only at those representatives. -/
structure DoubleCosets (j : G → H) (U : Z → Row G) (R : Row H) where
  chart : ∀ z, (U z).line.Chart R.line
  square (z : Z) (g : G) : (chart z).map ((U z).incl g) = R.incl (j g)
  apart (z t : Z) (u : (U z).W) (v : (U t).W) (k : R.line.K) :
    (chart z).map u * (chart z).base * R.line.incl k =
    (chart t).map v * (chart t).base → z = t
  cover (w : R.W) : ∃ z u k, (chart z).map u * (chart z).base * R.line.incl k = w

namespace DoubleCosets

variable {j : G → H} {U : Z → Row G} {R : Row H} (D : DoubleCosets j U R)

def join (x : Σ z, (U z).line.Points) : R.line.Points := (D.chart x.1).onPoints x.2

theorem bijective : Function.Bijective D.join := by
  constructor
  · rintro ⟨z,x⟩ ⟨t,y⟩ h
    have he : (D.chart z).point x.out = (D.chart t).point y.out := h
    obtain ⟨k,hk⟩ := (R.line.same _ _).mp he
    obtain rfl := D.apart z t x.out y.out k hk
    exact congrArg (Sigma.mk z) ((D.chart z).inj h)
  · intro y
    obtain ⟨z,u,k,hk⟩ := D.cover y.out
    refine ⟨⟨z,QuotientGroup.mk u⟩,?_⟩
    change (D.chart z).onPoints (QuotientGroup.mk u) = y
    rw [Line.Chart.apply_mk]
    exact ((R.line.same _ _).mpr ⟨k,hk⟩).trans (Quotient.out_eq y)

def matching : CosetMatch j U R where
  equiv := Equiv.ofBijective D.join D.bijective
  action z x g := by
    rw [← D.square z]
    exact (D.chart z).equivariant x _
  sign z x g a b ha hb := by
    rw [← D.square z] at hb
    exact (D.chart z).sign_eq ha hb

include D in
theorem character [Fintype Z] (g : G) : (∑ z, (U z).trace g) = R.trace (j g) :=
  D.matching.trace_eq g

end DoubleCosets

end BMSZ.Counting.Cartans
