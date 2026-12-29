import CombUnipotent.Analysis.NativeRallisBoundaryRank
import CombUnipotent.Analysis.NativeRallisDeckBounded
import CombUnipotent.Analysis.NativeRallisDeckTwist
import CombUnipotent.Analysis.IntegralCycleFamilyPadding
import CombUnipotent.Analysis.IntegralTenGenuine

/-! # Genuine signs and power bounds on arbitrary integral inputs -/

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
open BMSZ BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.RallisRange
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests BMSZ.Theory.GoodIntegral
open scoped Classical Fibres
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

theorem assigned_of_power {A : ClassicalGroup} {X : Type} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    {π : A.G →* (X →L[ℂ] X)} [T2Space X]
    {d : A.CoverData} {ys : DualPart}
    (ha : Layers.Admits A.dk A.native.K.subtype π)
    (hs : ∀ x, Continuous fun g ↦ π g x)
    (hg : InductionStep.Genuine A.native.defining π)
    (h : Boundary.Supported d ys π) :
    ∃ v, (assignment d ys).has π v := by
  obtain ⟨F, f, n, hn⟩ := h
  have hv : Cycle.Valid (shared A) (compact d.standard.line) ys f.compact := by
    apply Cycle.valid_iff.mpr
    refine ⟨Polarized.graded_noetherian f, ⟨n, hn⟩, ?_⟩
    exact graded_extension f (Weak.real_shared d) ha (A.native.paths_linear d.finite)
      (Weak.adjoint d hs) (Weak.factors d hg)
  exact ⟨_, hs, ha, F, f, hv, rfl⟩

theorem padded_class {A : ClassicalGroup} {X : Type} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    {π : A.G →* (X →L[ℂ] X)}
    {d : A.CoverData} {ys : DualPart} {v : MarkedCycle} {zs : DualPart}
    (h : (assignment d ys).has π v)
    (ht : ∀ i, (ys.drop i).sum = (zs.drop i).sum) :
    ∃ w, (assignment d zs).has π w := by
  obtain ⟨hs, ha, F, f, hv, _⟩ := h
  have hv' : Cycle.Valid (shared A) (compact d.standard.line) ys f.compact := hv
  obtain ⟨hN, ⟨n, hn⟩, he⟩ := Cycle.valid_iff.mp hv'
  have eq := same_ideal ht A.space
  have hn' : power F.Gr (Polarized.output A.space zs) n = ⊥ := by
    rw [← eq]
    exact hn
  have a : Cycle.Valid (shared A) (compact d.standard.line) zs f.compact :=
    Cycle.valid_iff.mpr ⟨hN, ⟨n, hn'⟩, he⟩
  exact ⟨_, hs, ha, F, f, a, rfl⟩

theorem determinant_power {A : ClassicalGroup} {X : Type} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    {π : A.G →* (X →L[ℂ] X)}
    {d : A.CoverData} {ys : DualPart} {v : MarkedCycle} (h : (assignment d ys).has π v)
    (γ : UnitaryCharacter A.G) {δ : Bool} (he : γ.val = choice A δ) :
    Boundary.Supported d ys (γ.twist π) := by
  have hχ : ∀ g, γ.val g * γ.val g = 1 := by
    rw [he]
    exact choice_square A δ
  obtain ⟨F, f, m, hm, _⟩ := ranked.twist d γ.val hχ (ranks d h)
  exact ⟨F, f, m, hm⟩

theorem genuine_lift {A : ClassicalGroup} {X : Type} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    {π : A.G →* (X →L[ℂ] X)} [FirstCountableTopology X]
    {S : ClassicalGroup} {l : ℕ} (Ω : Oscillator (S.G × A.G) l)
    {a : S.CoverData} {d : A.CoverData}
    (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
    (hn : Two.Normalized Ω a.standard.line d.standard.line)
    (hd : A.sig.kind = S.sig.kind.dual) :
    InductionStep.Genuine S.native.defining (Symplectic.full Ω π) := by
  have h := InductionStep.genuine_full D hn hd π (UnitaryCharacter.trivial S.G) (fun _ ↦ rfl)
  simpa only [InductionStep.lift, UnitaryCharacter.trivial_twist] using h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
