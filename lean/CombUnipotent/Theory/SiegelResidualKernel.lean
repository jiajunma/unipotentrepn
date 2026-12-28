import CombUnipotent.Theory.SiegelResidualUpper

/-! # The integral quotient annihilates every upper summand -/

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
variable (i : Cases s xs) (u : Copy P i)

theorem upper_section (a : R.native.K) :
    (chart P).compact (firstMap P (u.map (SiegelRankOne.vector F i))) a =
      (reciprocal (weight F i) a)⁻¹ *
        (chart P).compact (firstMap P (u.map (SiegelRankOne.vector F i))) 1 := by
  change value P (first s) (u.map (SiegelRankOne.vector F i)) a =
    _ * value P (first s) (u.map (SiegelRankOne.vector F i)) 1
  rw [← translate,← u.equivariant,vector,map_smul,map_smul,smul_apply,smul_eq_mul,
    reciprocal_apply,inv_inv]

theorem kills_vector (h : Simple Z) (hc : ClosedLower Z L) (ha : Disjoint Z L) :
    quotient P Z B c e p (firstMap P (u.map (SiegelRankOne.vector F i))) = 0 := by
  funext j
  rw [quotient_apply,Pi.zero_apply]
  apply (c j).paired.right
  intro w
  rw [(p j).adjoint]
  have hh := (ha _ ((e (reverse j)).socle h hc) _ (e (reverse j)).includes).2 i
  exact orthogonal P Z B (reverse j) h (e (reverse j)) (reciprocal (weight F i))
    ((regular F i).comp continuous_inv) hh (firstMap P (u.map (SiegelRankOne.vector F i))) _
    (upper_section P i u) w

theorem kills_row (h : Simple Z) (hc : ClosedLower Z L) (ha : Disjoint Z L)
    (x : F.space i) :
    quotient P Z B c e p (firstMap P (u.map x)) = 0 := by
  let f := (quotient P Z B c e p).comp ((firstMap P).comp u.map)
  have hi (g y) (hy : y ∈ f.ker) : F.action i g y ∈ f.ker := by
    change quotient P Z B c e p (firstMap P (u.map (F.action i g y))) = 0
    rw [u.equivariant]
    change quotient P Z B c e p ((factor P).τ g (firstMap P (u.map y))) = 0
    rw [equivariant,show quotient P Z B c e p (firstMap P (u.map y)) = 0 from hy,map_zero]
  have hn : SiegelRankOne.vector F i ≠ 0 := by
    intro hz
    apply u.nonzero
    rw [hz,map_zero]
  change x ∈ f.ker
  rcases simple F i f.ker f.isClosed_ker hi with ht|ht
  · have hv : SiegelRankOne.vector F i ∈ f.ker := kills_vector P Z B c e p i u h hc ha
    rw [ht] at hv
    exact (hn hv).elim
  rw [ht]
  exact Submodule.mem_top

theorem inclusion (v : ∀ j, Copy P j) (h : Simple Z) (hc : ClosedLower Z L)
    (ha : Disjoint Z L) :
    (upper P v).range ≤ (quotient P Z B c e p).ker := by
  rintro _ ⟨x,rfl⟩
  change quotient P Z B c e p (firstMap P (joint P v x)) = 0
  rw [joint_apply,map_sum,map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ kills_row P Z B c e p j (v j) h hc ha _

end BMSZ.Theory.SiegelResidual
