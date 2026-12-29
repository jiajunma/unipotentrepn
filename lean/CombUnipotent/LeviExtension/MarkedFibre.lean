import CombUnipotent.LeviExtension.Doubling
import CombUnipotent.Analysis.IntegralCycleSupport

/-! # The source fibre condition for every actual marked assignment -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open Cycle Cycle.Stabilizer BMSZ.Orbit.MYD BMSZ.Orbit.SYD _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Cayley.KS

open ClassicalSpace.PolarOrbit Graded
variable {S : ClassicalGroup} (d : S.CoverData) (xs : DualPart)

/-- Every summand uses a tested stabilizer weight at a point of the
prescribed orbit table. No multiplicity-free hypothesis is needed. -/
theorem reader_mem {M : Type} [AddCommGroup M] [Module (Poly S.V) M]
    [Module ℂ M] [IsScalarTower ℂ (Poly S.V) M]
    {w : S.native.K → M →+ M} (hv : (Weak.reader d xs).valid w) :
    (Weak.reader d xs).value w ∈ fibreSpan S.sig.kind xs S.space.gradingSignature := by
  let R := (index S xs).reduced.{0} (shared_normal S)
  obtain ⟨hM,⟨m,hm⟩,v,rfl,c,hc⟩ :=
    valid_iff.mp ((R.domain (shared_covers d) w).mp hv)
  let A := (Weak.reader d xs).via (compact d.standard.line)
  have ha : A.valid v := hv
  have hs := preserve c xs
  change A.value v ∈ _
  rw [Moment.Associated.powers ha hs m hm]
  apply Submodule.sum_mem
  intro j _
  have : Module.Finite (Poly S.V) (power M (output S.space xs) j) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  change (R.associated (shared_covers d)).value (hs.action j ∘ compact d.standard.line) ∈ _
  rw [R.thin (shared_covers d) (hc.layer hs j)
    (Moment.Associated.valid_layer ha hs j) (layer_killed M (output S.space xs) j)]
  exact Submodule.sum_mem _ fun i _ ↦ (index S xs).term_fibre (c.layer hs j) (kind S) i

theorem assignment_mem {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {π : S.G →* (X →L[ℂ] X)} {v : MarkedCycle} (h : (assignment d xs).has π v) :
    v ∈ fibreSpan S.sig.kind xs S.space.gradingSignature := by
  obtain ⟨F,g,hv,rfl⟩ := h.2.2
  exact reader_mem d xs hv

end BMSZ.Theory.LeviExtension
