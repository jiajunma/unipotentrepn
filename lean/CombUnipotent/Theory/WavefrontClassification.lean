import CombUnipotent.Theory.WavefrontPacket

/-! # Classification with geometric induction at every actual section -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace WavefrontRow.Data

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  {b : Catalog D M} {r : M.Registered D} (d : Data b r)

attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

/-- The plan in the classification includes the full real induced orbit
calculation for every character on each of its doubled rows. -/
def IntegralRows (L : LiftPlan) : Prop :=
  L = d.siegel.parabolic.registered.plan ∧ d.siegel.IntegralCycles L ∧
    ∀ {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
      d.OnRow p hd

theorem integral_rows : d.IntegralRows d.siegel.parabolic.registered.plan :=
  ⟨rfl,d.siegel.integral_cycles,fun p hd ↦ d.on_row p hd⟩

variable (k : Parameter)

/-- The unique good-parity label, its definite invariant form, the
marked cycles, actual integral equalities and all the induced ranks. -/
theorem theorem_2_1_cycles (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (geo : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {δ : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y) δ)
    (c : Infinitesimal δ (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (hh : cut (Annihilator.ideal δ)) :
    ∃! t : Labels k.xs k.s k.z,
      ∃ W : Actual (b.position k r) k.orbit t (label k d.siegel.parabolic t) Y,
        d.IntegralRows W.plan ∧ d.siegel.parabolic.VerifiedCycles k W ∧
          UnitaryLift.Unitarizable Y := by
  obtain ⟨t,⟨W,hi,hv,hu⟩,h⟩ := d.siegel.theorem_2_1_cycles k cut geo w hy hs hg e c hh
  refine ⟨t,⟨W,hv.plan.symm ▸ d.integral_rows,hv,hu⟩,?_⟩
  rintro t' ⟨V,hV,hV',hU⟩
  exact h t' ⟨V,hV.2.1,hV',hU⟩

end WavefrontRow.Data
end BMSZ.Theory
