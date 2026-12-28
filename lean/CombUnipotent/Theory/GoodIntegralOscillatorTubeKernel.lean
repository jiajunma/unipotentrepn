import CombUnipotent.Theory.GoodIntegralOscillatorTubeIsometry

/-! # Differentiating the kernel of compact evaluation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
open Analysis.OpenCell.Compact
open MvPolynomial
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

variable (b : Bool) (a : ℤ)

theorem rows : (e.picture B hc hψ).Rows := by
  let D := e.picture B hc hψ
  exact D.congruence_rows ((e.adapted D
    (e.polynomial_coordinates B hc hψ)).congruences (e.standard u))

theorem vanishes (p : Polynomials n) :
    (e.picture B hc hψ).embed b a p = 0 ↔
      ∀ x, eval (e.point u b x) p = 0 := by
  let D := e.picture B hc hψ
  constructor
  · intro h x
    have ht := D.evaluate b a p x
    change D.embed b a p = 0 at h
    rw [h,map_zero,zero_apply] at ht
    have hn : Quat.det R x ≠ 0 := norm_ne_zero_iff.mp ((Quat.unitary x).trans_ne one_ne_zero)
    have hc' : star b (Quat.det R x) ≠ 0 := by
      cases b
      · exact hn
      exact (map_ne_zero _).mpr hn
    exact (mul_eq_zero.mp ht.symm).resolve_left (zpow_ne_zero _ hc')
  intro h
  apply B.inj
  apply ContinuousMap.ext
  intro x
  rw [D.evaluate,map_zero,zero_apply]
  exact mul_eq_zero_of_right _ (h x)

theorem gradient (p : Polynomials n) (hp : Alternating p)
    (h₀ : (e.picture B hc hψ).embed b a p = 0) (i : Slot (Fin n)) :
    (e.picture B hc hψ).embed b a (pderiv i p) = 0 := by
  let D := e.picture B hc hψ
  have hb : Stable L ⊥ := by
    intro k v hv
    rw [Submodule.mem_bot] at hv
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  have hr (r t : Point (Fin n)) : D.embed b a (field (Skew.row r t) p) = 0 := by
    suffices h : D.embed b a (field (Skew.row r t) p) ∈ (⊥ : Submodule ℂ L.X) by
      rwa [Submodule.mem_bot] at h
    apply e.rows B hc hψ b a ⊥ hb r t p
    rw [Submodule.mem_comap,Submodule.mem_bot]
    exact h₀
  obtain ⟨v,s⟩ := i
  apply (e.vanishes B hc hψ b a _).mpr
  intro x
  let w : Vec n := fun j ↦ eval (e.point u b x) (pderiv (v,j) p)
  suffices hw : w = 0 from congrFun hw s
  apply e.kernel u x b
  intro i
  have h := (e.vanishes B hc hψ b a _).mp (hr i v) x
  have he (j) : eval (e.point u b x) (entry i j) = star b (e.Z u x i j) :=
    Variation.at_entry i j (D.skew_orientation b x)
  simpa only [skew_row _ _ hp,map_sum,map_mul,he,w] using h

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
