import CombUnipotent.AC.TraceDetection

/-! # Principal terms of ordered words and their scalar shifts -/

noncomputable section
namespace BMSZ.AC.PowerTraces
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit Symbols
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V}

open BMSZ.Analysis.SectionTen.InductionStep

variable {R : Type} [Ring R] [Algebra ℂ R] {B : Filtered R}
  {n : ℕ} {r s : R} {p q : Poly B.V}

/-- A polynomial representative for the term at a specified upper
bound on degree. The representative may give the zero class. -/
def HasSymbol (B : Filtered R) (n : ℕ) (r : R) (p : Poly B.V) : Prop :=
  ∃ hr : r ∈ B.V ^ n, (filtration B).term (n+1) ⟨r,hr⟩ = p • identity_symbol B

namespace HasSymbol

theorem zero (B : Filtered R) (n : ℕ) : HasSymbol B n 0 0 := by
  refine ⟨Submodule.zero_mem _,?_⟩
  change (filtration B).term (n+1) 0 = _
  rw [map_zero,zero_smul]

theorem one (B : Filtered R) : HasSymbol B 0 1 1 := by
  refine ⟨(identity_term B).prop,?_⟩
  rw [one_smul]
  rfl

theorem add (h : HasSymbol B n r p) (k : HasSymbol B n s q) :
    HasSymbol B n (r+s) (p+q) := by
  obtain ⟨hr,he⟩ := h
  obtain ⟨hs,hf⟩ := k
  refine ⟨Submodule.add_mem _ hr hs,?_⟩
  change (filtration B).term (n+1) (⟨r,hr⟩ + ⟨s,hs⟩) = _
  rw [map_add,he,hf,add_smul]

theorem sum {ι : Type} [Fintype ι] {r : ι → R} {p : ι → Poly B.V}
    (h : ∀ i, HasSymbol B n (r i) (p i)) :
    HasSymbol B n (∑ i, r i) (∑ i, p i) := by
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero _ _
  | @insert i t hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

theorem letter (h : HasSymbol B n r p) (u : B.V) (a : Coordinate B.V)
    (ha : (coordinates B).choose a = u) :
    HasSymbol B (n+1) (u.val * r) (MvPolynomial.X a * p) := by
  subst u
  obtain ⟨hr,he⟩ := h
  refine ⟨(filtration B).step a (n+1) r hr,?_⟩
  exact ((filtration B).term_act (n+1) ⟨r,hr⟩ a).trans (by rw [he,mul_smul])

/-- An arbitrary scalar shift is invisible at any positive degree. -/
theorem shift (h : HasSymbol B n r p) (hn : 0 < n) (t : ℂ)
    {J : Submodule R R} (hj : r - algebraMap ℂ R t ∈ J) :
    p • identity_symbol B ∈ graded_ideal B J := by
  obtain ⟨hr,he⟩ := h
  let F := filtration B
  have hs : algebraMap ℂ R t ∈ F.space n := by
    apply F.mono (show 1 ≤ n from hn)
    change algebraMap ℂ R t ∈ B.V ^ 0
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨t,rfl⟩
  let y : F.space (n+1) := ⟨_,F.mono (Nat.le_succ n) hs⟩
  let x : F.space (n+1) := ⟨r,hr⟩
  have hm := firstTerms_mem (F := F) (S := J.restrictScalars ℂ) (x := x-y) hj
  rw [map_sub,F.term_zero n y hs,sub_zero,show F.term (n+1) x = _ from he] at hm
  exact hm

end HasSymbol

end BMSZ.AC.PowerTraces
