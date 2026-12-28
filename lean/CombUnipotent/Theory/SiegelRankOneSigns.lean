import CombUnipotent.Theory.SiegelRankOneMean
import CombUnipotent.Theory.SiegelSeedExistence
import CombUnipotent.Theory.SiegelVacuumComparison

/-! # The two actual upper signatures and the signs of their vacuum weights -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open QuotientDual StarExact Family Family.SiegelFactors
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul
variable {s : Kind} {xs : DualPart} (hc : s = .Cstar) (hk : xs.sum = 2)
  (i : Cases s xs)

def direction (i : Cases s xs) : Bool := decide (i.val.1.1 = 0)

def label (b : Bool) : Signs × Bool := if b then ((0,2),false) else ((2,0),false)

include hc hk

theorem label_mem (b : Bool) : label b ∈ SectionTen.tests s xs.sum := by
  rw [hc,hk]
  cases b <;> decide

theorem recover : label (direction i) = i.val := by
  obtain ⟨⟨⟨p,q⟩,δ⟩,hi⟩ := i
  simp [SectionTen.tests,hc,hk,oddFree,mem_signatures,quaternionic,bothEven] at hi
  simp [direction,label]
  split <;> simp_all
  omega

theorem bijective : Function.Bijective (direction (s := s) (xs := xs)) := by
  constructor
  · intro i j h
    apply Subtype.ext
    rw [← recover hc hk i,← recover hc hk j,h]
  · intro b
    exact ⟨⟨label b,label_mem hc hk b⟩,by cases b <;> rfl⟩

variable {A U R : ClassicalGroup} {q : Signs} (F : ClassicalGroup.Family A U R s xs q)

include i F in
omit hk in
theorem large : R.sig.kind = .Dstar := by
  have ha : A.sig.kind = .Dstar := by rw [(F.d i).src,F.kind,hc]; rfl
  rcases (F.d i).signature.kinds with h | h
  · have he := h.2.1
    simp [ActualExtension.orth,ha] at he
  · exact h.1.trans ha

theorem signed :
    -exponent R.sig.kind (imbalance (F.S i).sig) = sign (direction i) := by
  have he := (F.signs i).trans (congrArg Prod.fst (recover hc hk i).symm)
  have hp := congrArg Prod.fst he
  have hq := congrArg Prod.snd he
  rw [large hc i F,imbalance]
  change ((F.S i).sig.p) = _ at hp
  change ((F.S i).sig.q) = _ at hq
  rw [hp,hq]
  cases direction i <;> decide

theorem untwisted : i.val.2 = false := by
  rw [← recover hc hk i]
  cases direction i <;> rfl

end BMSZ.Theory.SiegelRankOne
