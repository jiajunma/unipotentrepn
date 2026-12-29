import CombUnipotent.LeviExtension.MovingFlag
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicVariety

/-! # The orbit bound for normalized induction from a Levi extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open Cycle Cycle.Stabilizer Cayley.KS

variable {S U : ClassicalGroup} {d : S.CoverData} {d' : U.CoverData}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : S.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y}
  {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
  (e : S.V ≃ₗ[ℂ] middle U.space P)
  {R : Type} [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] P)
  {xs : DualPart} {v : SYD.Cycle}

/-- The ordinary associated variety estimate for one normalized
induction, before computing any orbit. It concerns the two diagonal
blocks of the Levi, the nilradical and the full complex saturation. -/
def SupportInclusion (F : Layers S.V X) (d' : U.CoverData)
    (ρ : U.G →* (Y →L[ℂ] Y)) : Prop :=
  Weak.variety d' ρ ⊆ @closure _ (Zariski.topology (End ℂ U.V))
    (jointSaturation hp e b (jointMatrices R F))

variable {s : Kind} (hs : RowType U.space s 0)
  (hk : 0 < finrank ℂ P) (hx : Parity (Orbit.orthogonal s) xs)
  (hd : finrank ℂ U.V = xs.sum + 2 * finrank ℂ P)
  (he : ∀ T ∈ S.space.g, e.conj T ∈ hp.adapted.space.g)
  (w : (Weak.actual d xs).has π v)
  (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype π F)
  (h : SupportInclusion hp e b F d' ρ)

include hs hk hx hd he w f h

theorem induced_point {T} (hT : T ∈ Weak.variety d' ρ) :
    Below T (induceComplex s (finrank ℂ P) xs) := by
  have hm := h hT
  rw [moving_flag hp e b he w f] at hm
  exact Weak.below_scalar hs.sign hk hx hd
    (fun Y hY ↦ (source_bounds hp e he w f Y hY).2) hm

/-- The bound at all primes on every good filtration follows from
the classical matrix inclusion. No target cycle assertion is used. -/
theorem induced_bound
    (g : Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ M) :
    Module.support (Poly U.V) M.Gr ⊆ PrimeSpectrum.zeroLocus
      (output U.space (induceComplex s (finrank ℂ P) xs) : Set (Poly U.V)) := by
  apply Weak.rank_support (d := d') g
  exact fun _ hT ↦ induced_point hp e b hs hk hx hd he w f h ⟨M,g,hT⟩

end BMSZ.Theory.LeviExtension
