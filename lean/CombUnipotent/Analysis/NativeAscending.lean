import CombUnipotent.Analysis.NativeFullChains

/-! # The ascending condition on the Harish-Chandra submodules of a full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open BMSZ.Analysis.SectionTen.Moment Moment.Fock StarExact.Decay

namespace HarishChandra

variable {V G K I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {i : K →* G} {π : G →* (E →L[ℂ] E)} [Fintype I] {P : Paths V G I}
  {D : Differential P π}

omit [Fintype I] in
theorem compact_stable (k : K) (x : E) (hx : x ∈ finiteSpace i π) :
    π (i k) x ∈ finiteSpace i π := by
  let U := Submodule.span ℂ (Set.range fun j ↦ π (i j) x)
  have : FiniteDimensional ℂ U := hx
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change (π (i j) * π (i k)) x ∈ U
  rw [← map_mul, ← map_mul]
  exact Submodule.subset_span (Set.mem_range_self _)

theorem ascending_of_trace (h : Function.Surjective P.coeff)
    (a : NoetherianAction D.act (finiteSpace i π)) :
    Stable (π := π) i D (finiteSpace i π) ∧
      WellFounded ((· > ·) : Parts (π := π) i D → _ → Prop) := by
  refine ⟨⟨le_rfl, compact_stable, (D.invariant_iff h _).mp a.stable⟩, ?_⟩
  let f (M : Parts (π := π) i D) : InvariantParts D.act (finiteSpace i π) :=
    ⟨M.val, M.prop.1, (D.invariant_iff h _).mpr M.prop.2.2⟩
  exact (InvImage.wf f a.acc).mono (fun _ _ hlt ↦ hlt)

end HarishChandra

namespace InductionStep.ClassicalGroup.SchrödingerPair

open Symplectic Fock.Schrodinger

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}

theorem full_ascending (a : CasselmanWallach P.source π) :
    AdmissibleACC P.target (full P.ω π) := by
  obtain ⟨D, h⟩ := P.full_noetherian a
  exact ⟨P.full_admissible a, D, HarishChandra.ascending_of_trace
    (D := D) (coordinates_surjective S.space) h⟩

end InductionStep.ClassicalGroup.SchrödingerPair
end BMSZ.Analysis.SectionTen
