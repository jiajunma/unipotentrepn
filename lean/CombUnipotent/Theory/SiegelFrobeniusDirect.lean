import CombUnipotent.Theory.SiegelFrobeniusJoint

/-! # The direct-sum statements of Lemma 7.9 from compact generation and separation -/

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
variable (e : ∀ j, Copy P j)

theorem closed_of_sum (h : ClosedSum P) : Closed P := by
  intro i f hf
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := F.space) i
  have he : f.range = (f.comp p).range := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨Pi.single i x,?_⟩
      change f (Pi.single (M := F.space) i x i) = f x
      rw [Pi.single_eq_same]
    rintro ⟨x,rfl⟩
    exact ⟨p x,rfl⟩
  rw [he]
  exact h _ fun g x ↦ hf g (x i)

theorem stable_sum (hc : ClosedSum P) : Stable P (joint P e).range := by
  refine ⟨hc _ (compatible P e),?_⟩
  rintro g _ ⟨x,rfl⟩
  exact ⟨_,compatible P e g x⟩

theorem generates (i : Cases s xs) : Occurs P (joint P e).range i := by
  obtain ⟨v,hv,h,he⟩ := (e i).occurs
  exact ⟨v,contains P i e hv,h,he⟩

theorem onto (hc : ClosedSum P) (h : Generate P) : Function.Surjective (joint P e) :=
  LinearMap.range_eq_top.mp (h _ (stable_sum P e hc) (generates P e))

/-- Only a distribution on each original Schrödinger representation,
the general closed-image property, and two statements about submodules
of the principal series enter here. -/
theorem direct (hs : s ≠ .Cstar) (h : Boundary P)
    (hc : ClosedSum P) (ha : Separate P) (hg : Generate P) : P.Decomposition := by
  let z := fun j ↦ Classical.choice (copy P j h)
  exact .direct hs (joint P z)
    ⟨injective P z (closed_of_sum P hc) ha,onto P z hc hg⟩ (compatible P z)

end BMSZ.Theory.SiegelFrobenius
