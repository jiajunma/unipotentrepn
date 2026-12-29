import CombUnipotent.Howe.VacuumEquiv
import CombUnipotent.Howe.VacuumIntegral

/-!
# The compact character spaces of the full and integral lifts

The comparison on a nonzero quotient is the map on representatives.
It is an equivalence even when both character spaces are zero.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open MeasureTheory Theory.GoodCoinvariant Theory.InducedUnitary Theory.WavefrontRow.Incidence
open QuotientDual Symplectic Heisenberg BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.Moment.Layers (image_topology)

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (E →L[ℂ] E)} {σ : S.G →* (Y →L[ℂ] Y)}
  {q : CompletedTensor E (Model P.dim) →L[ℂ] Y}

theorem JointMap.vacuum_equiv (j : P.JointMap π σ q)
    (a : CasselmanWallach P.source π) (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) :
    ∃ e : P.vacuumSource π ≃L[ℂ] P.vacuumTarget σ,
      ∀ x, (e x).val = q (pureTensor x.val (Vacuum.vector P.dim)) := by
  have := a.poly
  have := a.separated
  have := j.separated
  have := image_topology q j.openMap j.onto
  have := (j.smooth a).poly
  let b := JointMap.openJoint j
  have hn : b.restrict.Nonzero := by
    by_contra h
    exact j.nonzero (CompletedTensor.ext _ _ fun u w ↦
      Classical.byContradiction fun e ↦ h ⟨u,w,e⟩)
  have sx : (Germs.action π).Simple := by
    obtain ⟨x,w,hx⟩ := hn
    refine ⟨nontrivial_of_ne x 0 (fun h ↦ hx ?_),s⟩
    subst x
    exact LinearMap.congr_fun (map_zero b.restrict.B) w
  refine SchrödingerPair.vacuum_equiv (P := P) (X := Germs.action π)
    (Y := Germs.action σ) b.restrict a sx (j.smooth a) hn ?_
  intro U hc hu
  apply top_unique
  intro y _
  obtain ⟨z,rfl⟩ := b.onto y
  refine CompletedTensor.induct z (hc.preimage b.map.continuous) hu ?_
  intro v w hv hw
  change b.map (v+w) ∈ U
  rw [map_add]
  exact U.add_mem hv hw

theorem full_joint (a : CasselmanWallach P.source π) [Nontrivial (LiftSpace P.ω π)] :
    P.JointMap π (full P.ω π) (differences P.ω π).mkQL := by
  let M := differences P.ω π
  have : Nontrivial (CompletedTensor E (Model P.dim) ⧸ M) :=
    inferInstanceAs (Nontrivial (LiftSpace P.ω π))
  refine ⟨(P.full_casselmanWallach a).separated,M.mkQ_surjective,M.isOpenMap_mkQ,
    ?_,fun _ _ ↦ rfl,?_⟩
  · obtain ⟨z,hz⟩ := exists_ne (0 : CompletedTensor E (Model P.dim) ⧸ M)
    obtain ⟨w,rfl⟩ := M.mkQ_surjective z
    exact fun e ↦ hz (DFunLike.congr_fun e w)
  intro g z
  exact (Submodule.Quotient.eq M).mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,z,rfl⟩))

theorem full_vacuum_equiv (a : CasselmanWallach P.source π)
    (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) [Nontrivial (LiftSpace P.ω π)] :
    ∃ e : P.vacuumSource π ≃L[ℂ] P.vacuumTarget (full P.ω π),
      ∀ x, (e x).val = (differences P.ω π).mkQ (pureTensor x.val (Vacuum.vector P.dim)) :=
  (full_joint (P := P) a).vacuum_equiv a s

theorem integral_vacuum_equiv {J : Pairing E Y} {dg : Measure A.G} [dg.IsHaarMeasure]
    {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
    {q' : Seminorm ℂ (CompletedTensor Y (Model P.dim))} {c : ℝ}
    (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) p q' c)
    (a : CasselmanWallach P.source π) (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
    [Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker)] :
    ∃ e : P.vacuumSource π ≃L[ℂ] P.vacuumTarget ((Symplectic.target P.ω).onQuotient I),
      ∀ x, (e x).val = I.form.ker.mkQ (pureTensor x.val (Vacuum.vector P.dim)) :=
  (integral_joint I).vacuum_equiv a s

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
