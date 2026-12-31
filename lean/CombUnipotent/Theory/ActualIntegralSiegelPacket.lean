import CombUnipotent.Theory.ActualIntegralJoint

/-! # The registered forms, integrals and stabilizer classes of Theorem 2.1 -/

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

namespace GoodSiegel.Data

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r) (k : Parameter)

section
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

/-- Every isometric intertwiner admitted by the comparison preserves
the integral and the selected cycle for each permitted label. -/
def OnChart (q : m.parabolic.DoubledChart p hd) : Prop :=
  let L := m.parabolic.registered.plan
  let t := q.selectedLift
    (c := (Catalog.category r m.groups.smooth).continuous_neg (Catalog.components r m.groups.smooth))
    (L.rep p.tail)
  let P := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
  PacketComparison m.parabolic p hd q ∧
  ∀ i : Aligned (L.next p) t (chain L p.tail) (chain L p) P,
    Joint L p (b.covers p) hd q.Z.family t i

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem on_chart (q : m.parabolic.DoubledChart p hd) : m.OnChart p hd q := by
  have h := packet_comparison m.parabolic p hd q
  exact ⟨h,fun i ↦ joint m.parabolic.registered.plan p
    (characterLaw_reset (m.parabolic.registered.stages p)) (b.covers p) (b.cycles p)
    hd q.Z.family _ i q.Z.readings h.1⟩

def DoubledCycles : Prop :=
  ∃ (z : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r m.groups.pairs)
    ((Catalog.category r m.groups.smooth).continuous_neg
      (Catalog.components r m.groups.smooth)) p hd)
    (P : z.Z.family.SiegelFactors) (h : z.Sections P .fixed),
    m.OnChart p hd (z.chartAt P h)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem doubled_cycles : m.DoubledCycles p hd := by
  obtain ⟨z,P,h⟩ := m.charts p hd
  exact ⟨z,P,h,m.on_chart p hd (z.chartAt P h)⟩

end

attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

/-- The single quotient is used at every nonempty row. The second
comparison starts in defining dimension two. -/
def IntegralCycles (L : LiftPlan) : Prop :=
  m.Integrals L ∧
  let R := m.parabolic.registered.plan
  ∀ {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)),
    (∀ e : Fin 2, e.val < twists (x :: xs) p.kind →
      ∀ I : (R.next p).Integral (chain R p.tail),
        FamilyBounds.Realized (b.covers p) (SquareRoot.orbit p)
          (IntegralLabel.signed (b.stages.obj p) e ((R.next p).quotient (chain R p.tail) I))
          (ACResult.linearPre e p.cycle)) ∧
    ∀ hd : 2 ≤ (b.stages.obj p).sig.dim, m.DoubledCycles p hd

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem integral_cycles : m.IntegralCycles m.parabolic.registered.plan := by
  refine ⟨m.integrals,fun p ↦ ⟨?_,m.doubled_cycles p⟩⟩
  intro e he I
  have h := chain_cycle m.parabolic.registered.plan p
    (characterLaw_reset (m.parabolic.registered.stages p)) e he I
  change (b.stages.obj p).cycles.has _ _ at h
  rw [b.cycles p] at h
  exact FamilyBounds.realized _ h

/-- In good parity the cycle on the given action, its definite form,
and both signed integral formulas use the identical recursion. -/
theorem theorem_2_1_cycles
    (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (geo : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {δ : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y) δ)
    (c : Infinitesimal δ (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (hh : cut (Annihilator.ideal δ)) :
    ∃! t : Labels k.xs k.s k.z,
      ∃ W : Actual (b.position k r) k.orbit t (label k m.parabolic t) Y,
        m.IntegralCycles W.plan ∧ m.parabolic.VerifiedCycles k W ∧
          UnitaryLift.Unitarizable Y := by
  obtain ⟨t,⟨W,hW⟩,hu⟩ := m.parabolic.theorem_2_1_cycles k cut geo w hy hs hg e c hh
  refine ⟨t,⟨W,hW.plan.symm ▸ m.integral_cycles,hW,W.unitary⟩,?_⟩
  rintro t' ⟨V,_,hV,_⟩
  exact hu t' ⟨V,hV⟩

end GoodSiegel.Data

end BMSZ.Theory
