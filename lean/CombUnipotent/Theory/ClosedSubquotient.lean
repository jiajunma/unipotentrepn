import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationQuotient
import CombUnipotent.Analysis.StarCompactSubspace
import CombUnipotent.Theory.OperatorAction
import CombUnipotent.Theory.SiegelLengthBound
import CombUnipotent.Theory.InducedUnitaryHilbert
import CombUnipotent.Unitary.Series

/-! # Closed subspaces and simple Hausdorff quotients of continuous actions -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.StarExact Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open InducedUnitary (operators)
open SiegelResidual
open scoped Classical

structure Frechet (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] : Prop where
  t2 : T2Space E
  first : FirstCountableTopology E
  poly : PolynormableSpace ℂ E
  complete : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)

theorem Frechet.of_complete (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E] [FirstCountableTopology E] [PolynormableSpace ℂ E]
    [CompleteSpace E] : Frechet E :=
  ⟨inferInstance,inferInstance,inferInstance,by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance⟩

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]

theorem Frechet.sub (hx : Frechet X) (N : Submodule ℂ X) (hc : IsClosed (N : Set X)) :
    Frechet N := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := hx
  have : IsUniformAddGroup N := IsUniformAddGroup.comap N.subtype
  have : FirstCountableTopology N := by
    change FirstCountableTopology ↥(N : Set X)
    infer_instance
  have : CompleteSpace N := IsClosed.completeSpace_coe
  exact of_complete _

namespace Images
variable {R : ClassicalGroup} {A : Theory.Action R.G}

abbrev Stable (A : Theory.Action R.G) (N : Submodule ℂ A.V) :=
  ∀ g x, x ∈ N → A.act g x ∈ N

def cut (A : Theory.Action R.G) (N : Submodule ℂ A.V) (e : Stable A N) :
    Theory.Action R.G :=
  WavefrontRow.Incidence.Germs.action (restricted (operators A) N e)

def out (A : Theory.Action R.G) (N : Submodule ℂ A.V)
    (c : IsClosed (N : Set A.V)) (e : Stable A N) : Theory.Action R.G :=
  WavefrontRow.Incidence.Germs.action (Globalization.quotient (operators A) N e)

def ProperMax (A : Theory.Action R.G) (M : Submodule ℂ A.V) :=
  M < ⊤ ∧ ∀ N, Subrepresentation (operators A) N → M < N → N = ⊤

variable {M : Submodule ℂ A.V} (c : IsClosed (M : Set A.V)) (s : Stable A M)

def exact_cut : UnitaryLift.ShortExact (cut A M s) A (out A M c s) where
  i := M.subtypeL
  q := M.mkQL
  inc _ _ := rfl
  proj _ _ := rfl
  closed := c.isClosedEmbedding_subtypeVal
  openMap := M.isOpenMap_mkQ
  onto := M.mkQ_surjective
  exactness := by
    change M.mkQ.ker = M.subtype.range
    rw [Submodule.ker_mkQ,Submodule.range_subtype]

theorem simple_quotient (h : ProperMax A M) : (out A M c s).Simple := by
  constructor
  · change Nontrivial (A.V ⧸ M)
    exact (Submodule.Quotient.nontrivial_iff).mpr h.1.ne
  intro N hc hs
  let K := N.comap M.mkQ
  have hk : Subrepresentation (operators A) K :=
    ⟨hc.preimage M.continuous_mkQ,fun g x hx ↦ hs g (M.mkQ x) hx⟩
  have hm : M ≤ K := by
    intro x hx
    change M.mkQ x ∈ N
    exact (show M.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hx) ▸ N.zero_mem
  rcases hm.eq_or_lt with e|e
  · left
    apply bot_unique
    intro y hy
    obtain ⟨x,rfl⟩ := M.mkQ_surjective y
    exact (Submodule.mem_bot ℂ).mpr ((Submodule.Quotient.mk_eq_zero _).mpr
      (show x ∈ M from e.symm ▸ (show x ∈ K from hy)))
  right
  have he := h.2 K hk e
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x,rfl⟩ := M.mkQ_surjective y
  exact show x ∈ K from he.symm ▸ Submodule.mem_top

end Images
end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
