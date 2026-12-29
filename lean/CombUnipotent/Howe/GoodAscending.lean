import CombUnipotent.AC.Upper
import CombUnipotent.Analysis.IntegralTenGradedSub

/-!
# The ascending chain condition for an algebraic good filtration

Only the ambient filtration is used. In particular there is no
chain condition in the hypotheses on an invariant subspace.
-/

noncomputable section
namespace BMSZ.AC.HC

open Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup X] [Module ℂ X] [Group G] {Q : ClassicalSpace V}
  {s : Cover G Q} (M : HC s X) {F : Layers V X}
  (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (direction Q u))

/-- Leading terms of an invariant subspace in the fixed ambient module. -/
def partSymbols (ha : ∀ u, F.act u = M.D (direction Q u)) (U : M.Parts) :
    Submodule (Poly V) F.Gr where
  toAddSubmonoid := (firstTerms F U.val).toAddSubmonoid
  smul_mem' p z hz := by
    apply polynomial_stable (F := F) (S := U.val) _ p z hz
    intro a x hx
    rw [ha]
    exact U.prop.2 _ x hx

include hF in
theorem partSymbols_strict : StrictMono (M.partSymbols ha) := by
  intro S T h
  refine lt_iff_le_not_ge.mpr ⟨firstTerms_le (F := F) h.le, fun e ↦ h.not_ge ?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := hF.exhaustive x
  exact recover (F := F) h.le e n hn hx

include hF ha in
theorem good_ascending : WellFounded ((· > ·) : M.Parts → _ → Prop) := by
  have := (M.noetherian hF ha).wf
  exact (InvImage.wf (M.partSymbols ha)
    (wellFounded_gt (α := Submodule (Poly V) F.Gr))).mono
      (fun _ _ hlt ↦ M.partSymbols_strict hF ha hlt)

end BMSZ.AC.HC
