import CombUnipotent.LeviExtension.Registered

/-! # Matching the arbitrary Levi extension with the doubling charts -/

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

variable {S U A : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams S U A s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y} {v : MarkedCycle}

variable {H L I R : Type} [Group H] [Group L] [Fintype I]
  [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] u.split.flag)
  {p : S.G × H →* L} {τ : L →* (X →L[ℂ] X)} {Q : Paths R H I}
  {B : Moment.Differential Q (linearAction p τ)}
  (r : WavefrontRow.Pair Z u (restriction p τ) ρ)
  (z : ZeroSection (Z.phase k).source r.L B)

include Z in
theorem source_kind : S.sig.kind = s.dual := by
  rw [(Z.family.d i).src,Z.family.kind]

include Z in
theorem target_kind : U.sig.kind = s.dual := by
  rw [(Z.family.d i).tgt,Z.family.kind]

theorem adapted_signature :
    S.space.gradingSignature = (flag u).adapted.space.gradingSignature := by
  rw [S.native.matched.signature,Z.family.source,middle_signature]

/-- Rewriting the shape of the table does not change the single
comparison object, including its domain of bounded modules. -/
theorem same_point {t : Kind} {α β γ : DualPart}
    (h : α = β) (ht : RowType U.space t 0)
    (ha : ∀ j, j ∈ (orbitRanks U.space α).points ↔
      j ∈ SignedAt t γ U.space.gradingSignature)
    (hb : ∀ j, j ∈ (orbitRanks U.space β).points ↔
      j ∈ SignedAt t γ U.space.gradingSignature)
    (E : Type) [AddCommGroup E] [Module ℂ E] [Module (Poly U.V) E]
    [IsScalarTower ℂ (Poly U.V) E] [IsNoetherian (Poly U.V) E]
    (c : OrbitCycle U.space γ) :
    WavefrontRow.point (orbitRanks U.space α) ht ha E c =
      WavefrontRow.point (orbitRanks U.space β) ht hb E c := by
  subst β
  rfl

/-- The same comparison object is already used by the doubling
construction. Neither the cycles nor the graded modules change. -/
theorem model_eq :
    comparison (d := (Z.phase k).source) (d' := (Z.phase i).target)
      (flag u) (row_type (F := Z.family) (k := k))
      (source_kind Z) (target_kind Z) (adapted_signature Z u)
      z.good r.right r.source r.target = WavefrontRow.model Z u r := by
  simp only [comparison,WavefrontRow.model]
  congr 1
  have := Polarized.graded_noetherian r.right
  apply same_point
  rw [u.split.rank]
  rfl

/-- The matrix inclusion at the joint filtration is equivalent
to the usual ungraded inclusion used in the scalar charts. -/
theorem inclusion_iff [SeparatingDual ℂ X] :
    SupportInclusion (flag u) (middle_equiv u) b r.L (Z.phase i).target ρ ↔
      Weak.induction_inclusion u (Z.phase k).source (Z.phase i).target (restriction p τ) ρ := by
  rw [SupportInclusion,saturation_eq,Weak.induction_inclusion,
    Weak.variety_eq (d := (Z.phase k).source) r.left]
  rfl

end BMSZ.Theory.LeviExtension
