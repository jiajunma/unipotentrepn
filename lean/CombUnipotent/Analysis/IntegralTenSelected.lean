import CombUnipotent.Analysis.IntegralTenCombine
import CombUnipotent.Analysis.IntegralTenAll

/-! # The summand picked by the extended painting -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

open ClassicalGroup

def entry : Entry A.toClassicalGroup := ⟨S.toClassicalGroup,S.cycles,T.l,T.Ω,T.before⟩

variable (P : Program S A)
  {U R : ClassicalGroup} (F : Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs)
  {b : Witness X}

def Selected : Prop := F.entry ⟨P.index,P.in_tests⟩ = T.entry

theorem selected_range (he : T.Selected P F) (r : T.Source P b) :
    -(kappa S.sig.kind P.orbit.sum (A.signs.1+A.signs.2) : ℝ) - 1 < A.order := by
  have h := (F.split P.setup P.member ⟨P.index,P.in_tests⟩).kappa
  have eq : F.S ⟨P.index,P.in_tests⟩ = S.toClassicalGroup := congrArg Entry.S he
  rw [eq] at h
  rw [← h]
  exact r.doubling

theorem combined_ambient (he : T.Selected P F) (h : F.Combined X.π b.pair A.cycle) :
    Nonempty (T.Ambient P b) := by
  obtain ⟨a,c,ha,hd⟩ := h
  have hs := ha ⟨P.index,P.in_tests⟩
  rw [show F.entry ⟨P.index,P.in_tests⟩ = T.entry from he] at hs
  obtain ⟨p,q,z,I,hf,hi⟩ := hs
  exact ⟨⟨a,c,hd,⟨p,q,z,I⟩,hf,hi⟩⟩

theorem selected_ambient (he : T.Selected P F) (r : T.Source P b)
    (geo : F.UpperBounds X.π b.pair A.order A.cycle)
    (hp : F.PrincipalData X.π b.pair A.cycle) :
    Nonempty (T.Ambient P b) :=
  T.combined_ambient P F he (F.combine P.setup P.member X.strong b.bound
    (T.selected_range P F he r) geo ⟨P.index,P.in_tests⟩ hp)

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
