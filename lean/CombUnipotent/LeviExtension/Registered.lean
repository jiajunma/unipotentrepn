import CombUnipotent.LeviExtension.Induced
import CombUnipotent.LocalData

/-! # Proposition 9.5 with separate character registrations -/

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
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y}
  {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
  (e : S.V ≃ₗ[ℂ] middle U.space P)
  {R : Type} [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] P)
  {xs : DualPart} {v : SYD.Cycle}

variable [IsTopologicalAddGroup X] {H L I : Type} [Group H] [Group L] [Fintype I]
  {p : S.G × H →* L} {τ : L →* (X →L[ℂ] X)} {Q : Paths R H I}
  {B : Moment.Differential Q (linearAction p τ)} (z : ZeroSection d F B)
  {s : Kind} (hs : RowType U.space s 0) (hS : S.sig.kind = s) (hU : U.sig.kind = s)
  (hsig : S.space.gradingSignature = hp.adapted.space.gradingSignature)
  (he : ∀ T ∈ S.space.g, e.conj T ∈ hp.adapted.space.g)
  (hk : 0 < finrank ℂ P) (hb : Orbit.second xs ≤ finrank ℂ P)
  (hx : Parity (Orbit.orthogonal s) xs)
  (hd : finrank ℂ U.V = xs.sum + 2 * finrank ℂ P)
  (w : (Weak.actual d xs).has (restriction p τ) v)
  [IsTopologicalAddGroup Y] (a : SmoothModerate U ρ)
  (hg : InductionStep.Genuine U.native.defining ρ)
  (g : Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ M)
  (m : OrbitCycle hp.adapted.space xs)
  (n : OrbitCycle U.space (induceComplex s (finrank ℂ P) xs))
  {D : LocalData} [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn D)]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn D)]

include he hk hb hx hd w a hg

/-- JAMS Proposition 9.5 for the Levi extension with the given
second-factor derivatives. The general parabolic support inclusion is
a separate hypothesis. Both character registrations refer to the
same real cycles and actual good filtrations. -/
theorem proposition_9_5 (hi : SupportInclusion hp e b F d' ρ)
    (sv : comparison (d := d) (d' := d') hp hs hS hU hsig z.good g m n ∈ D.characterFamilies)
    (hw : comparison (d := d) (d' := d') hp hs hS hU hsig z.good g m n ∈ D.topFamilies) :
    (∀ {N : Layers U.V Y},
      Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ N →
      WavefrontRow.bounded (orbitRanks U.space (induceComplex s (finrank ℂ P) xs)) N.Gr) ∧
    (Weak.actual d' (induceComplex s (finrank ℂ P) xs)).has ρ
      (SYD.inductionMap s (finrank ℂ P) v) :=
  of_comparisons hp hs hS hU hsig z.good g m n hk hb w
    (hFamilySchmidVilonen.out _ sv)
    (hTopWavefront.out _ hw) e b hx hd he hi a hg

end BMSZ.Theory.LeviExtension
