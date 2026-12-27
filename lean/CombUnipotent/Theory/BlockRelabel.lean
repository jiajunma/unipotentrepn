import CombUnipotent.Theory.SectionExact
import CombUnipotent.Theory.DistributionLinear

/-! # Relabel a smooth filtration by a character block with a support bound -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
open Langlands (pull)
namespace CharacterSpace
variable {D : LocalData} [LocalAssumptions D] {T : Tower} {s : Kind} {z : Signs}
    {G : Type} [Group G] {A : CharacterSpace G} {I : Type} {b : A.Block I}
    {X Y : Action G} {f : G →* T.G s z} {u : Action (T.G s z)} {J : Set I} {a : T.A}

/-- Relabel any actual series, retaining a prescribed support bound.
No choice of Jordan–Hölder multiplicities on the target is required. -/
theorem Block.relabel {n : T.A →₀ ℕ} (h : T.Factors s z u n)
    (hc : A.ClosedUnderSubobjects)
    (locate : ∀ a, T.Irr s z a → a ∈ n.support →
      ∃ i ∈ J, Nonempty (Action.Match (pull f (T.rep s z a)) (b.π i)))
    (m : Action.Match (pull f u) X) (hx : X ∈ A.cw) :
    ∃ w, A.Filtration b.π X w ∧ ∀ j ∈ w.support, j ∈ J := by
  induction h generalizing X with
  | zero h =>
    have : Subsingleton (pull f _).V := h
    exact ⟨0,.zero hx (Function.Surjective.subsingleton m.onto),by simp⟩
  | @step x v w a ha e _ ih =>
    have hs (i : T.A) (hi : i ∈ w.support) :
        i ∈ (PacketWeight.atom a + w).support := by
      rw [Finsupp.mem_support_iff,add_apply]
      exact (Nat.add_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).ne'
    obtain ⟨i,hi,⟨p⟩⟩ := locate a ha (by simp [PacketWeight.atom])
    let seq := (pullExact f e).across m p
    obtain ⟨l,hl,hl'⟩ := ih (fun i h k ↦ locate i h (hs i k)) (.refl _) (hc seq hx)
    refine ⟨_,.step i hl hx (b.member i) seq,?_⟩
    intro j hj
    by_cases he : i = j
    · exact he ▸ hi
    have : j ∈ l.support := by simpa [Finsupp.mem_support_iff,he] using hj
    exact hl' _ this

end CharacterSpace

end BMSZ.Theory
