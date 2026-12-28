import CombUnipotent.Theory.SiegelFrobeniusDirect

/-! # The quaternionic direct comparison from irreducibility of the principal series -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests

open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult

theorem only_upper (hs : s = .Dstar) : Subsingleton (Cases s xs) := by
  subst s
  constructor
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  apply Subtype.ext
  simp [SectionTen.tests,oddFree] at hi hj
  exact hi.trans hj.symm

theorem only_target (hs : s = .Dstar) : Subsingleton (Characters s) := by
  subst s
  simp only [Characters,reduceCtorEq,or_self,↓reduceIte]
  infer_instance

theorem separate_of_one (hs : s = .Dstar) : Separate P := by
  have := only_upper (xs := xs) hs
  exact fun _ _ _ _ _ _ _ ↦ Subsingleton.elim ..

theorem generate_of_simple (h : Positive.Irreducible (fun g ↦ (act P g).toLinearMap)) :
    Generate P := by
  intro M hM he
  rcases h M hM.1 hM.2 with h'|h'
  · obtain ⟨v,hv,hn,_⟩ := he P.k
    rw [h'] at hv
    exact (hn hv).elim
  exact h'

theorem dstar (hs : s = .Dstar) (h : Boundary P) (hc : ClosedSum P)
    (hi : Positive.Irreducible (fun g ↦ (act P g).toLinearMap)) :
    P.Decomposition :=
  direct P (by simp [hs]) h hc (separate_of_one P hs) (generate_of_simple P hi)


theorem single (hs : s = .Dstar) (h : Boundary P)
    (hc : ∀ f : F.space P.k →L[ℂ] (P.series (first s)).X,
      (∀ g x, f (F.action P.k g x) = (P.series (first s)).τ g (f x)) →
      IsClosed (f.range : Set (P.series (first s)).X))
    (hi : Positive.Irreducible (fun g ↦ ((P.series (first s)).τ g).toLinearMap)) :
    ∃ f : F.space P.k →L[ℂ] (P.series (first s)).X,
      Function.Bijective f ∧ ∀ g x, f (F.action P.k g x) = (P.series (first s)).τ g (f x) := by
  obtain ⟨j,e,he,hn,hg,_⟩ := realizes P P.k h
  have := only_target hs
  obtain rfl : j = first s := Subsingleton.elim ..
  refine ⟨e,⟨he,LinearMap.range_eq_top.mp ?_⟩,hg⟩
  have ha (g x) (hx : x ∈ e.range) : (P.series (first s)).τ g x ∈ e.range := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_,hg g y⟩
  rcases hi e.range (hc e hg) ha with hz|hz
  · have ht : e (SiegelRankOne.vector F P.k) ∈ e.range := ⟨_,rfl⟩
    rw [hz] at ht
    exact (hn ht).elim
  exact hz

end BMSZ.Theory.SiegelFrobenius
