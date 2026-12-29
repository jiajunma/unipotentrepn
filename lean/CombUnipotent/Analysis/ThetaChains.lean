import CombUnipotent.Analysis.ThetaFiltration
import CombUnipotent.Analysis.IntegralTenChain

/-!
# Algebraic submodules of the compact finite vectors

The leading terms of a submodule form a polynomial submodule in a good filtration.
Inclusion is strict on comparable submodules. No closedness is required.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open BMSZ.Analysis.SectionTen.Moment QuotientDual StarExact.Decay
open InductionStep

namespace HarishChandra

variable {E G K V I : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  [Fintype I] {i : K →* G} {π : G →* (E →L[ℂ] E)} {P : Paths V G I}
  {F : Layers V E} {D : Differential P π}

/-- Algebraic submodules use the axes of the given differential. -/
def symbols (F : Layers V E) (h : D.act = F.act) (M : Parts (π := π) i D) :
    Submodule (Poly V) F.Gr where
  toAddSubmonoid := (firstTerms F M.val).toAddSubmonoid
  smul_mem' p z hz := by
    apply polynomial_stable (S := M.val) _ p z hz
    intro a x hx
    rw [← h, Differential.act_apply]
    exact M.val.sum_mem fun j _ ↦ M.val.smul_mem _ (M.prop.2.2 j x hx)

theorem symbols_strict (g : Layers.Good P i π F) (h : D.act = F.act) :
    StrictMono (symbols (π := π) (i := i) F h) := by
  intro M N hmn
  refine lt_iff_le_not_ge.mpr ⟨firstTerms_le (F := F) hmn.le, fun e ↦ hmn.not_ge ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := g.exhaustive x (N.prop.1 hx)
  exact recover hmn.le e n hn hx

theorem acc_of_filtration (g : Layers.Good P i π F) (h : D.act = F.act) :
    WellFounded ((· > ·) : Parts (π := π) i D → _ → Prop) := by
  have := (graded_noetherian g).wf
  exact (InvImage.wf (symbols (π := π) (i := i) F h)
    (wellFounded_gt (α := Submodule (Poly V) F.Gr))).mono
      (fun _ _ hlt ↦ symbols_strict g h hlt)

end HarishChandra

namespace InductionStep.ClassicalGroup.Theta

open HarishChandra Theory.GoodIntegral.Generation

variable {A : ClassicalGroup} {d : A.CoverData}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)} {F : Layers A.V E}

/-- Good filtrations for the canonical axes control every algebraic ascending chain. -/
theorem chains (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F) :
    ∃ D : Differential (A.native.paths d.finite) π,
      HarishChandra.Stable (π := π) A.native.K.subtype D (finiteSpace A.native.K.subtype π) ∧
      WellFounded ((· > ·) : Parts (π := π) A.native.K.subtype D → _ → Prop) := by
  obtain ⟨D, h⟩ := g.differential
  refine ⟨D, ⟨le_rfl, ?_, ?_⟩, acc_of_filtration g h⟩
  · intro k x hx
    obtain ⟨n, hn⟩ := g.exhaustive x hx
    exact (g.exhausts _).mpr ⟨n, g.stable n k x hn⟩
  intro j x hx
  obtain ⟨n, hn⟩ := g.exhaustive x hx
  obtain ⟨a, ha⟩ := line_coordinate d D j
  rw [← ha, h]
  exact (g.exhausts _).mpr ⟨n + 1, F.step a n x hn⟩

end InductionStep.ClassicalGroup.Theta
end BMSZ.Analysis.SectionTen
