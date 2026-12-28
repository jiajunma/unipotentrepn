import CombUnipotent.Theory.SiegelOneMatrix

/-! # Left translations on the graph and multiplicity one in each actual branch -/

noncomputable section

namespace BMSZ.Theory.SiegelOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {Q : Form ι b} {n : ℕ}
  (E : SiegelWitt.Basis u Q)

theorem left (t : R.native.K) :
    ∃ j, E.Z j = E.Z t ∧ ∀ a, E.Z (a*j) = E.Z t * E.Z a := by
  have h₁ : SiegelWitt.Isometry Q 1 := by
    constructor
    · simp
    rw [Q.value,Matrix.transpose_one,mul_one,Q.left,Matrix.conjTranspose_one]
  obtain ⟨j,hj,hj'⟩ := SiegelTranslate.both E (E.Z t) 1 (E.real t) h₁
  have h (a : R.native.K) : E.Z (a*j) = E.Z t * E.Z a := by
    rw [SiegelTranslate.matrix,hj,hj',Matrix.conjTranspose_one,mul_one]
  exact ⟨j,by simpa only [one_mul,SiegelRotation.base,mul_one] using h 1,h⟩

def sides (h : Model.Normalized S n)
    (hc : ∀ a c, E.Z c = E.Z a → χ c = χ a)
    (hs : ∀ v ∈ C.primary, ∀ a, χ a ≠ 1 → S.compact v a = 0) : Sides S C where
  support := hs
  side a := SiegelRotation.compact E (E.real a)
  inside a ha := (hc a _ (SiegelRotation.image _ _)).trans ha
  same a := SiegelRotation.constant E h a _ (SiegelRotation.image _ _)
  left t ht := by
    obtain ⟨j,hj,he⟩ := left E t
    refine ⟨j,(hc t _ hj).trans ht,fun a ↦ SiegelRotation.constant E h _ _ ?_⟩
    rw [SiegelRotation.translate,he]

open SiegelResidual
variable (P : SiegelProblem)

def orthogonal {m : ℕ} {Q : Form (Fin m) false}
    (E : SiegelWitt.Basis P.factors.chart Q) (hs : P.s = .C ∨ P.s = .M) :
    Sides (sections P) (SiegelComponent.split P hs) :=
  sides E (SiegelGraph.normalized P (hs.imp_right Or.inl))
    (fun a c h ↦ by rw [component E a,component E c,h])
    (fun v hv a ha ↦ (SiegelComponent.first_support P hs v).mp hv a
      ((sq_eq_one_iff.mp (determinant_square P.R a)).resolve_left ha))

def quaternionic {m : ℕ} {Q : Form (Fin m) true}
    (E : SiegelWitt.Basis P.factors.chart Q) (hs : P.s = .Dstar) :
    Sides (sections P) (connected (factor P.factors)) :=
  sides E (SiegelGraph.normalized P (.inr (.inr hs))) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ha ↦ (ha rfl).elim)

end BMSZ.Theory.SiegelOne
