import CombUnipotent.Analysis.NativeRallisBoundaryRank
import CombUnipotent.Analysis.IntegralCycleFamilyGeometry

/-! # Regular descent of the annihilating ideal for a full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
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
open FullBound

variable {S A : ClassicalGroup} (a : S.CoverData) (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  (hn : Two.Normalized Ω a.standard.line d.standard.line)
  (hd : A.sig.kind = S.sig.kind.dual) {xs : DualPart}
  (hr : DualPart.RegularDescent xs (finrank ℂ A.V))
  (ht : xs.sum = finrank ℂ S.V) {v : MarkedCycle}
  (hx : (assignment d (DualPart.momentDescent xs (finrank ℂ A.V))).has π v)

include D hn hd hr ht hx in
set_option maxHeartbeats 1050000 in
/-- Use the prescribed polarization for the whole regular descent.
In particular the extra first column in the smaller orbit can be
nonzero. No multiplicity hypothesis enters the symbol calculation. -/
theorem regular_power : Boundary.Supported a xs (Symplectic.full Ω π) := by
  obtain ⟨_,hu,F,g,hg,_⟩ := hx
  have hv : Cycle.Valid (shared A) (compact d.standard.line)
      (DualPart.momentDescent xs (finrank ℂ A.V)) g.compact := hg
  obtain ⟨_,⟨m,hp⟩,z,he,b,hb⟩ := Cycle.valid_iff.mp hv
  have heq : (shared A).rep = (src S A).rep := rfl
  have hx' : Cycle.Extends (src S A) (compact d.standard.line) g.compact :=
    ⟨z,he,change_compatible heq b,
      change_algebraic heq (shared_correction A) (law hd).left.2 hb _⟩
  let W := S.space.polarization A.space
  let I := Fin (finrank ℂ W)
  let f : (I → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let β := W.subtype.comp f.toLinearMap
  let α := (S.space.bilAdjoint A.space).comp β
  let _ := (pullback α β).toAlgebra
  let _ := (pullback β α).toAlgebra
  have h₁ := SquareRoot.towers α β
  have h₂ := SquareRoot.towers β α
  have hβ : LinearMap.range β = W := by
    unfold β
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have hk : LinearMap.ker β = ⊥ :=
    LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp f.injective)
  have c : Polarized S.space A.space xs α β :=
    ⟨D.howe,hβ,hk,fun _ ↦ rfl,hr,ht,rfl,rfl⟩
  have := hu.separated
  exact Residual.fock_power (t := tgt S A) a.finite Ω d.finite (src_covers d.standard.line S)
    (tgt_covers a.standard.line A) (agreement a.standard.line d.standard.line hn) D
    (Native.actions c (src S A) (tgt S A)) c hu g hx' (m := m) hp

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
