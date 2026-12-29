import CombUnipotent.LeviExtension.RealEquation

/-! # The support bound and the actual weak class of the normalized induction -/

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

variable (e : S.V ≃ₗ[ℂ] middle U.space P)
  {R : Type} [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] P)
  (hx : Parity (Orbit.orthogonal s) xs)
  (hd : finrank ℂ U.V = xs.sum + 2 * finrank ℂ P)
  (he : ∀ T ∈ S.space.g, e.conj T ∈ hp.adapted.space.g)
  (hi : SupportInclusion hp e b F d' ρ)
  [IsTopologicalAddGroup Y] (a : SmoothModerate U ρ)
  (hg : InductionStep.Genuine U.native.defining ρ)

include hx hd he hi a hg

/-- The rank bound comes only from the support inclusion, and
the character identity is used only to compute the weak cycle. -/
theorem of_comparisons :
    (∀ {N : Layers U.V Y},
      Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ N →
      WavefrontRow.bounded (orbitRanks U.space (induceComplex s (finrank ℂ P) xs)) N.Gr) ∧
    (Weak.actual d' (induceComplex s (finrank ℂ P) xs)).has ρ
      (SYD.inductionMap s (finrank ℂ P) v) := by
  have := a.poly
  have := a.separated
  have upper : ∀ {N : Layers U.V Y},
      Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ N →
      WavefrontRow.bounded (orbitRanks U.space (induceComplex s (finrank ℂ P) xs)) N.Gr :=
    fun q ↦ induced_bound hp e b hs hk hx hd he w f hi q
  exact ⟨upper,Weak.actual_of_rank d' _ hg (Weak.adjoint d' a.strong) a.strong a.admits
    ⟨M,g,induced_reading (d' := d') hp hs hS hU hsig f g m n hk hb w sv hw (upper g)⟩⟩

end BMSZ.Theory.LeviExtension
