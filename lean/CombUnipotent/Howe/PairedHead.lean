import CombUnipotent.Howe.JointInverse
import CombUnipotent.Howe.JointDescent
import CombUnipotent.Howe.SmoothMaximal
import CombUnipotent.Howe.Consequences

/-!
# The paired target is the simple head on the dual input

Identify the occurrence relation with open quotients of the actual
Hausdorff full lift. For the quotient onto the paired target the
kernel is precisely the unique maximal proper closed submodule.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Theory Theory.InducedUnitary

theorem simple_kernel {G : Type} [Group G] {Z Y : Action G}
    (k : Analysis.SectionTen.InductionStep.Howe (operators Z))
    (s : Y.Simple) {q : Z.V →L[ℂ] Y.V} (hq : Z.Intertwines Y q)
    (hs : Function.Surjective q) (ho : IsOpenMap q) :
    ∀ N : Invariant (operators Z), MaximalIn (whole (operators Z)) N ↔ N.val = q.ker := by
  have := s.1
  let B : Invariant (operators Y) := ⟨⊥,isClosed_singleton,fun g y h ↦ by
    rw [Submodule.mem_bot] at h
    rw [h,map_zero]
    exact Submodule.zero_mem _⟩
  have hb : MaximalIn (whole (operators Y)) B := by
    refine ⟨proper_iff.mpr bot_ne_top,?_⟩
    intro M _ hm
    exact Subtype.ext ((s.2 M.val M.prop.1 M.prop.2).resolve_right (proper_iff.mp hm))
  have hk := pull_maximal hq hs ho hb
  have he : (pull hq B).val = q.ker := by
    ext z
    rfl
  intro N
  constructor
  · intro hn
    exact (congrArg Subtype.val (k N _ hn hk)).trans he
  intro hn
  exact (show N = pull hq B from Subtype.ext (hn.trans he.symm)).symm ▸ hk

end BMSZ.Howe.SmoothTower

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic QuotientDual
open BMSZ.Howe.SmoothTower

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  [PolynormableSpace ℂ U.V]
  (a : Contragredient P.source (operators X) (operators U) J)

include a in
theorem paired_iff_quotient (sx : X.Simple) (su : U.Simple)
    (hy : CasselmanWallach P.target (operators Y)) (sy : Y.Simple) :
    P.howePair.Paired X Y ↔ (P.fullObject (operators U)).Quotient Y :=
  (paired_iff_related a sx su).trans (quotient_iff_related P a.right su hy sy).symm

include a in
theorem paired_head (su : U.Simple) (h : P.howePair.Paired X Y) :
    ∃ q : (P.fullObject (operators U)).V →L[ℂ] Y.V,
      (P.fullObject (operators U)).Intertwines Y q ∧ Function.Surjective q ∧ IsOpenMap q ∧
      ∀ N : Invariant (full P.ω (operators U)), MaximalIn (whole (full P.ω (operators U))) N ↔
        N.val = q.ker := by
  have := su.1
  obtain ⟨q,he,hs,ho⟩ := (paired_iff_quotient a h.2.1 su h.2.2.1 h.2.2.2.1).mp h
  exact ⟨q,he,hs,ho,simple_kernel (Z := P.fullObject (operators U)) (Y := Y)
    (P.full_kernel a.right su.2) h.2.2.2.1 he hs ho⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
