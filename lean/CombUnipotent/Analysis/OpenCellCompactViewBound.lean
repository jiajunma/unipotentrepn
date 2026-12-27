import CombUnipotent.Analysis.OpenCellCompactViewWeight

/-! # Reducing the ambient compact-picture estimate to the ordered chamber -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

def rate (R : ClassicalGroup) (s : Kind) : Coord R.sig.rank → ℝ :=
  growth R.sig.kind.alpha R.sig.kind.beta (R.sig.kind.nu R.sig.dim)
    (Cutoff.exponent R.sig.kind R.sig.dim (Diagonal.Forms.parameter s))

def Wallach (ψ : p.large →* ℂ) : Prop :=
  ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ t ∈ Polar.ordered R.sig,
    (∫ u : R.native.K, p.weight ψ (u*axial R t) ∂R.dk) ≤
      c * poly n t * Real.exp (rate R s t)

theorem bound_profile {ψ : p.large →* ℂ} (h : p.Wallach ψ) :
    ExpBound (rate R s) (fun t ↦ Cutoff.spherical R.dk (p.profile ψ t)) := by
  obtain ⟨c,n,hc,h⟩ := h
  refine ⟨c,n,hc,fun t ↦ ?_⟩
  change Cutoff.spherical R.dk (p.profile ψ t) ≤ _
  by_cases ht : t ∈ Polar.ordered R.sig
  · rw [p.profile_on ht]
    exact h t ht
  · have hh : Cutoff.spherical R.dk (p.profile ψ t) = 0 := by
      simp [Cutoff.spherical,profile,ht]
    rw [hh]
    exact mul_nonneg (mul_nonneg hc.le (poly_nonneg _ _)) (Real.exp_pos _).le

variable {X V : Type*}
  [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  {l : X →L[ℂ] C(R.native.K,ℂ)} {r : V →L[ℂ] C(R.native.K,ℂ)}
  {f : X → U.G → ℂ} {π : R.G →* (X →L[ℂ] X)}
  {ψ : p.large →* ℂ}

def view (hψ : Continuous ψ) (L : Values p.large R.native.K.subtype F.ι l f)
    (hs : ∀ t : p.large, L.scalar t = p.char ψ t)
    (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))
    (r : V →L[ℂ] C(R.native.K,ℂ)) :=
  p.shift.view continuous_subtypeVal (p.char_cont hψ) L hs p.closed_large hπ F.j r

def ambientBound (hψ : Continuous ψ) (L : Values p.large R.native.K.subtype F.ι l f)
    (hs : ∀ t : p.large, L.scalar t = p.char ψ t)
    (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))
    (r : V →L[ℂ] C(R.native.K,ℂ)) (hj : Continuous F.j) (h : p.Wallach ψ) :
    Family.AmbientBound (p.view hψ L hs hπ r) s F.j where
  σ := p.profile ψ
  profile g := p.profile_eq hψ (F.j g)
  estimate := p.bound_profile h
  measurable := by
    have hm : Measurable (fun x : A.G × R.native.K ↦ (F.j x.1,x.2)) :=
      (hj.measurable.comp measurable_fst).prodMk measurable_snd
    have h₁ := (p.shift.measurable continuous_subtypeVal (p.char_cont hψ)).comp hm
    exact h₁
  move := by
    have hm : Measurable (fun x : A.G × R.native.K ↦ (F.j x.1,x.2)) :=
      (hj.measurable.comp measurable_fst).prodMk measurable_snd
    have h₂ := p.shift.meas.comp hm
    exact h₂

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
