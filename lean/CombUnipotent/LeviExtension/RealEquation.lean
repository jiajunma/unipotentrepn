import CombUnipotent.LeviExtension.Comparison

/-! # The top wavefront identity and the induced signed labels -/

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
  {xs : DualPart} {v : SYD.Cycle}

open BMSZ.Moment.Signed

variable {s : Kind} (hs : RowType U.space s 0)
    (hS : S.sig.kind = s) (hU : U.sig.kind = s)
    (hsig : S.space.gradingSignature = hp.adapted.space.gradingSignature)

variable (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype π F)
    (g : Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ M)
    (m : OrbitCycle hp.adapted.space xs)
    (n : OrbitCycle U.space (induceComplex s (finrank ℂ P) xs))

variable (hk : 0 < finrank ℂ P) (hb : Orbit.second xs ≤ finrank ℂ P)
  (w : (Weak.actual d xs).has π v)
  (sv : (comparison (d := d) (d' := d') hp hs hS hU hsig f g m n).SchmidVilonen)
  (hw : WavefrontRow.WavefrontEquation
    (comparison (d := d) (d' := d') hp hs hS hU hsig f g m n))

include hk hb w sv hw

/-- Barbasch's top character identity and the source comparison
determine the signed target labels without using a target bound. -/
theorem encoded_induction :
    RealClasses.encode n = SYD.inductionMap s (finrank ℂ P) v := by
  have eq : n = hp.orbitMap s xs m :=
    hw () (source_bound f w) _ ((hp.geometric_rule_iff hs hk hb).mpr rfl)
  rw [eq,hp.encode_map hs hk hb,
    encoded_source (d' := d') hp hs hS hU hsig f g m n w sv]

/-- The target comparison applies on the bounded domain. -/
theorem induced_reading
    (ht : WavefrontRow.bounded (orbitRanks U.space (induceComplex s (finrank ℂ P) xs)) M.Gr) :
    (orbitRanks U.space (induceComplex s (finrank ℂ P) xs)).reads M.Gr
      (SYD.inductionMap s (finrank ℂ P) v) := by
  rw [← encoded_induction (d' := d') hp hs hS hU hsig f g m n hk hb w sv hw]
  exact target_reading (d := d) (d' := d') hp hs hS hU hsig f g m n ht sv

end BMSZ.Theory.LeviExtension
