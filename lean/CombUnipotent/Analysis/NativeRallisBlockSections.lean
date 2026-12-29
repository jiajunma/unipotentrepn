import CombUnipotent.Analysis.NativeRallisBlockExponent
import CombUnipotent.Analysis.NativeRallisBlockBound

/-! # Normalized sections and the integral on a fixed block system -/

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

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

namespace BlockRow
variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}

/-- The smooth compact realization and the normalized scalar for a single
degenerate principal series. No representation on the preceding row occurs. -/
structure ScalarSection (u : F.Coordinates) (ψ : u.frame.native.large →* ℂ)
    (L : Sections R) where
  compact : L.X →L[ℂ] C(R.native.K,ℂ)
  inj : Function.Injective compact
  full : FullScalar compact (u.frame.native.large.comap R.native.K.subtype)
    (Extension.restriction R.native.K.subtype (u.frame.native.char ψ))
    (Extension.smooth {d | Direction d})
  formula : ∀ (x : L.X) (t : u.frame.native.large) (b : R.native.K),
    compact (L.τ (t.val * R.native.K.subtype b) x) 1 =
      u.frame.native.char ψ t * compact x b

namespace ScalarSection
variable {u : F.Coordinates} {ψ : u.frame.native.large →* ℂ} {L L' : Sections R}

theorem translate (S : ScalarSection u ψ L) (x : L.X) (b : R.native.K) :
    S.compact (L.τ (R.native.K.subtype b) x) 1 = S.compact x b := by
  simpa using S.formula x 1 b

end ScalarSection

variable {AG UG RG : ClassicalGroup} (Fₘ : BlockRow AG UG RG s)
  {E U₁ : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup U₁] [Module ℂ U₁] [UniformSpace U₁] [PolynormableSpace ℂ U₁]
  [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U₁] [CompleteSpace U₁] [T2Space U₁]
  [FirstCountableTopology E] [FirstCountableTopology U₁]

/-- The open-orbit output of Theorem 7.5 before the wavefront calculation. -/
def IntegralData (ρ : AG.G →* (E →L[ℂ] E)) (B : Pairing E U₁)
    (L : Sections RG) (Y : Sections UG) : Prop :=
  ∃ (hL : L.Dual) (_hY : Y.Dual),
    letI := hL.add
    letI := hL.mod
    letI := hL.top
    Presents AG.dg (Symplectic.coefficients ρ B) hL.Q (L.τ ∘ Fₘ.j) (L.τ ∘ Fₘ.ι) Y.τ

end BlockRow
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
