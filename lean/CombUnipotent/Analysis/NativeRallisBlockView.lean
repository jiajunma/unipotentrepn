import CombUnipotent.Analysis.NativeRallisBlockMeasure

/-! # Compact weight, profile and action on a prescribed block system -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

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
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace BlockPlane
variable {C C' C₀} (p : BlockPlane C C' C₀ F m₀ Z)

open Cutoff
open NativePlane (axial ordered)
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

def weight (ψ : p.large →* ℂ) (g : R.G) : ℝ := ‖p.char ψ (p.shift.factor g 1)‖

variable {ψ : p.large →* ℂ} (hψ : Continuous ψ)
include hψ in
theorem weight_pk (t : p.large) (u : R.native.K) :
    p.weight ψ ((t : R.G)*u) = ‖p.char ψ t‖ := by
  obtain ⟨φ,_,hφ⟩ := p.norm_exists hψ
  have h (g : R.G) : φ g = ‖p.char ψ (p.shift.factor g 1)‖₊ := by
    have h₀ := p.shift.factorization g 1
    rw [map_one,one_mul] at h₀
    exact (congrArg φ h₀).symm.trans (hφ _ _)
  exact congrArg NNReal.toReal ((h _).symm.trans (hφ _ _))

include hψ in
theorem weight_compact (g : R.G) (u : R.native.K) :
    p.weight ψ (g*u) = p.weight ψ g := by
  obtain ⟨t,v,rfl⟩ := p.decompose g
  rw [mul_assoc]
  exact (p.weight_pk hψ t (v*u)).trans (p.weight_pk hψ t v).symm

include hψ in
theorem weight_factor (g : R.G) (u : R.native.K) :
    p.weight ψ (u*g) = ‖p.char ψ (p.shift.factor g u)‖ :=
  (congrArg (p.weight ψ) (p.shift.factorization g u)).symm.trans (p.weight_pk hψ _ _)

def profile (ψ : p.large →* ℂ) (t : Coord R.sig.rank) (u : R.native.K) : ℂ :=
  if t ∈ Polar.ordered R.sig then p.weight ψ (u*axial R t) else 0

theorem profile_on {t : Coord R.sig.rank} (ht : t ∈ Polar.ordered R.sig) :
    spherical R.dk (p.profile ψ t) =
      ∫ u : R.native.K, p.weight ψ (u*axial R t) ∂R.dk := by
  unfold Cutoff.spherical
  simp [profile,ht,weight]

include hψ in
theorem profile_eq (g : R.G) :
    spherical R.dk (fun k ↦ p.char ψ (p.shift.factor g k)) =
      spherical R.dk (p.profile ψ (R.native.coord g)) := by
  rw [p.profile_on (ordered g),← NativePlane.radial _ (p.weight_compact hψ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ (p.weight_factor hψ _ u).symm)

variable {X V : Type*}
  [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  {l : X →L[ℂ] C(R.native.K,ℂ)} {r : V →L[ℂ] C(R.native.K,ℂ)}
  {f : X → U.G → ℂ} {π : R.G →* (X →L[ℂ] X)}

def view (hψ : Continuous ψ) (L : Values p.large R.native.K.subtype F.ι l f)
    (hs : ∀ t : p.large, L.scalar t = p.char ψ t)
    (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))
    (r : V →L[ℂ] C(R.native.K,ℂ)) :=
  p.shift.view continuous_subtypeVal (p.char_cont hψ) L hs p.closed_large hπ F.j r

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
