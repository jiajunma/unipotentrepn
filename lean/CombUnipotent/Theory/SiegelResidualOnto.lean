import CombUnipotent.Theory.SiegelResidualRows

/-! # Surjectivity onto the full product of lower quotients -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
variable {L : Sections R} (B : Dual P L) (r : Lower xs)
variable {T : Set (R.G → ℂ)}
  (c : ∀ j, SmoothDual Z j T)
  (e : ∀ j, Image P Z B j)
  (p : ∀ j, Projection P Z B j (c j) (e (reverse j)))

theorem supported (g : R.G) (v : Z.space r) :
    Z.action g (Pi.single r v) = Pi.single r (row Z r g v) := by
  funext j
  change row Z j g (Pi.single (M := Z.space) r v j) = _
  by_cases h : j = r
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,map_zero,Pi.single_eq_of_ne h]

theorem single (h : Simple Z) (hc : ClosedLower Z L) (ha : Disjoint Z L)
    (hi : ClosedImages (factor P).τ Z.action) (v : Z.space r) :
    Pi.single r v ∈ (quotient P Z B c e p).range := by
  let q := quotient P Z B c e p
  let ι := ContinuousLinearMap.single ℂ Z.space r
  let N := q.range.comap ι.toLinearMap
  have hN : IsClosed (N : Set (Z.space r)) :=
    (hi q (equivariant P Z B c e p)).preimage ι.continuous
  have hm (g x) (hx : x ∈ N) : row Z r g x ∈ N := by
    obtain ⟨w,hw⟩ := hx
    refine ⟨(factor P).τ g w,?_⟩
    change q ((factor P).τ g w) = Pi.single r (row Z r g x)
    change q w = Pi.single r x at hw
    exact (equivariant P Z B c e p g w).trans
      ((congrArg (Z.action g) hw).trans (supported Z r g x))
  change v ∈ N
  rcases h r N hN hm with ht|ht
  · obtain ⟨w,hn,hw⟩ := single_test P Z B r c e p h hc ha
    have hw' : w ∈ N := hw
    rw [ht] at hw'
    exact (hn hw').elim
  rw [ht]
  exact Submodule.mem_top

theorem surjective (h : Simple Z) (hc : ClosedLower Z L) (ha : Disjoint Z L)
    (hi : ClosedImages (factor P).τ Z.action) :
    Function.Surjective (quotient P Z B c e p) := by
  intro x
  change x ∈ (quotient P Z B c e p).range
  rw [← Finset.univ_sum_single x]
  exact Submodule.sum_mem _ fun j _ ↦ single P Z B j c e p h hc ha hi _

end BMSZ.Theory.SiegelResidual
