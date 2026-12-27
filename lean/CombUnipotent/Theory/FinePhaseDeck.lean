import CombUnipotent.Theory.FinePhaseKernel

/-! # The kernel in the metaplectic compact intersection has just the two deck sheets -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
variable {b : DualPart}
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open GLUnitary (standard project)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ}
open Analysis.SectionTen.InductionStep
open ClassicalGroup.NativeMiddle
open FineMatrix.Native
variable (S : ClassicalGroup) (d : S.CoverData) (hm : S.sig.kind = .M)
    (F : Frame S.space n) (e : Fin n ≃ Slots b)

include hm

theorem compact_ext (h k : (full S).compact) (he : (full S).act h = (full S).act k)
    (hc : character S d h = character S d k) : h = k :=
  compactPair_injective d hm (Prod.ext (S.matrix.rep.injective he) hc)

/-- The nonidentity sheet exists even when the list of blocks is empty. -/
theorem deck_lift : ∃ z : ((full S).parabolic F e).comap (full S).compact.subtype,
    projection (full S) F e z = 1 ∧ character S d z.val = -1 := by
  obtain ⟨k,hk,hc⟩ := deck S d hm
  obtain ⟨z,hz,he⟩ := (full S).kernel_levi F e k hk
  exact ⟨z,(congrArg (project b ℝ) he).trans (map_one _),(congrArg _ hz).trans hc⟩

theorem sheets (hs : Spans F) (hχ : FineExterior.Half ((full S).rho F) (character S d))
    (z : ((full S).parabolic F e).comap (full S).compact.subtype)
    (hz : projection (full S) F e z = 1) (hc : character S d z.val = -1)
    (k : ((full S).parabolic F e).comap (full S).compact.subtype)
    (hk : projection (full S) F e k = 1) : k = 1 ∨ k = z := by
  have he := kernel _ _ _ hs _ hk
  have h : character S d k.val ^ 2 = 1 := by
    rw [hχ,(full S).kernel_rho F _ he,det_one]
  rcases sq_eq_one_iff.mp h with h|h
  · exact Or.inl (Subtype.ext (compact_ext S d hm k.val 1
      (he.trans (map_one (full S).act).symm) (h.trans (map_one _).symm)))
  exact Or.inr (Subtype.ext (compact_ext S d hm k.val z.val
    (he.trans (kernel _ _ _ hs _ hz).symm) (h.trans hc.symm)))

end BMSZ.Theory.FinePhase
