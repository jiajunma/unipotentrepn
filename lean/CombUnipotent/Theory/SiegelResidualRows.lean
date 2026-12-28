import CombUnipotent.Theory.SiegelResidualTest

/-! # The quotient map has a nonzero test vector on each coordinate separately -/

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

def quotient : (factor P).X →L[ℂ] (∀ j, Z.space j) :=
  ContinuousLinearMap.pi (fun j ↦ (p j).map)

theorem quotient_apply (x : (factor P).X) : quotient P Z B c e p x r = (p r).map x := rfl

theorem equivariant (g : R.G) (x : (factor P).X) :
    quotient P Z B c e p ((factor P).τ g x) = Z.action g (quotient P Z B c e p x) := by
  funext j
  exact (p j).equivariant _ _

theorem single_test (h : Simple Z) (hc : ClosedLower Z L) (ha : Disjoint Z L) :
    ∃ v : Z.space r, v ≠ 0 ∧ Pi.single r v ∈ (quotient P Z B c e p).range := by
  obtain ⟨x,t,hx,hn⟩ := lower_test P Z B _ (e (reverse r))
  refine ⟨(p r).map x,fun hz ↦ hn ?_,x,?_⟩
  · rw [← (p r).adjoint,hz,map_zero]
  funext j
  change (p j).map x = _
  by_cases hj : j = r
  · subst j
    rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hj]
  apply (c j).paired.right
  intro w
  rw [(p j).adjoint]
  refine orthogonal P Z B _ h _ _ (lower_cont Z _) ?_ x t hx w
  have hh := (ha _ ((e (reverse j)).socle h hc) _ (e (reverse j)).includes).1
  intro ht
  exact hj (congrArg reverse (hh (reverse r) ht))

end BMSZ.Theory.SiegelResidual
