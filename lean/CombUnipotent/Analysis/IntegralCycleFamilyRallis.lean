import CombUnipotent.Analysis.IntegralCycleFamilySections
import CombUnipotent.Analysis.OpenCellCompactTenFamily

/-! # The exact real-form indices of the Rallis decomposition -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
open Moment.Cycle.Stabilizer.FamilyBounds
variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {β : ℝ} {t : MarkedCycle} (Fₘ : Family AG UG RG s xs q)

open scoped InnerProductSpace

variable {E U : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] [FirstCountableTopology E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U] [FirstCountableTopology U]
  {ρ : AG.G →* (E →L[ℂ] E)} {σ : AG.G → U →L[ℂ] U} {B : Pairing E U}

/-- The two characters in Lemma 7.9(a), or the single character in
(b) and (c). The quotient in (d) has its own signature set. -/
abbrev Characters (s : Kind) := Fin (if s = .B ∨ s = .D then 2 else 1)

theorem characters_card (s : Kind) :
    (Fintype.card (Characters s) : ℤ) = doubleFactor s := by
  cases s <;> simp [Characters,doubleFactor]

abbrev Lower (xs : DualPart) := ↥(signatures .Cstar (xs.sum - 2))

/-- All and only the even signatures of the residual dimension occur.
This includes the zero signature when the original dimension is two. -/
theorem lower_signatures (n : Signs) :
    n ∈ signatures .Cstar (xs.sum - 2) ↔ n.1 + n.2 = xs.sum - 2 ∧ bothEven n := by
  simp [quaternionic]

attribute [local instance] StarExact.full_smul

/-- The external representation-theoretic data of Lemma 7.9 on the
actual oscillator spaces. In (d) the quotient is indexed by all the
lower signatures. The full lifts there are required to have the
graded presentation of Lemma 8.4. -/
inductive Rallis (ρ : AG.G →* (E →L[ℂ] E)) (σ : AG.G → U →L[ℂ] U)
    (B : Pairing E U) : Prop
  | direct
    (hs : s ≠ .Cstar)
    {L : Characters s → Sections RG} {Y : Characters s → Sections UG}
    (p : ∀ j, NativeSections.{0,0,0,0,0,0,0,0} Fₘ ρ σ B (L j) (Y j))
    (e : (∀ k, Fₘ.space k) ≃L[ℂ] (∀ j, (L j).X))
    (he : ∀ g z, e (piAct Fₘ.action g z) = piAct (fun j a ↦ (L j).τ a) g (e z))
  | residual
    (hC : s = .Cstar)
    (Z : Fₘ.Residue (Lower xs))
    (signs : ∀ r, ((Z.H r).sig.p,(Z.H r).sig.q) = r.val)
    {L : Sections RG} {Y : Sections UG}
    (sectionData : NativeSections.{0,0,0,0,0,0,0,0} Fₘ ρ σ B L Y)
    {f : (∀ k, Fₘ.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct Fₘ.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hg : ∀ (M : Submodule ℂ Y.X), IsClosed (M : Set Y.X) →
      ∀ h : ∀ g y, y ∈ M → Y.τ g y ∈ M, SchwartzGenerated UG.dg
        (RadialGrowth.weight UG.native.coord) UG.native.K.subtype (restricted Y.τ M h))
    (a : UG.CoverData)
    (hw : Fₘ.W.Visible (UG.native.paths a.finite) UG.native.K.subtype
      (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ r, Smaller.{_,_,_,_,_,0,0,0,0} (UG.native.paths a.finite) UG.native.K.subtype
      xs.sum (Z.lifts ρ r))

set_option maxHeartbeats 1800000 in
/-- Both the direct decomposition and the exact sequence supply the
principal-series comparison at the very same source pairing. -/
theorem from_rallis
    (hsetup : Setup s xs q)
    (ht : t ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (d : AG.CoverData)
    (ha : (assignment d (DualPart.momentDescent xs (q.1+q.2))).has ρ t)
    (hgen : InductionStep.Genuine AG.native.defining ρ)
    (hp : QuotientDual.Paired (⇑ρ) σ B)
    (h : QuotientDual.Bounded AG.native.geometry AG.sig.kind.mult β AG.native.profile ρ B)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < β)
    (z : Fₘ.Rallis ρ σ B) : Fₘ.PrincipalData ρ B t := by
  cases z with
  | direct _ p e he =>
    exact Fₘ.principal_direct (characters_card s)
      (fun j ↦ Fₘ.from_sections hsetup ht d ha hgen hp h hβ (p j)) e he
  | residual hC Z _ sec hi hf hsurj ho hk he hg _ hw hl =>
    exact Fₘ.principal_residual Z hC (Fₘ.from_sections hsetup ht d ha hgen hp h hβ sec)
      hi hf hsurj ho hk he hg hw hl

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
