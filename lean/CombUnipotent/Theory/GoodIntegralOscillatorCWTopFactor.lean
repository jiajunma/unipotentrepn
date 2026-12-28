import CombUnipotent.Theory.GoodIntegralOscillatorCWHeight

/-! # A simple quotient from a bounded strict filtration -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
variable (a : Object R A) (b : Object R B) (m : LiftMultiplicity R)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hi : Function.Injective f)

variable {l : ℕ}

def ProperMax (A : Theory.Action R.G) (M : Submodule ℂ A.V) :=
  M < ⊤ ∧ ∀ N, Subrepresentation (operators A) N → M < N → N = ⊤

theorem last_proper [Nontrivial A.V] (h : AtMost (operators A) l) :
    ∃ M, Subrepresentation (operators A) M ∧ ProperMax A M := by
  let P (n : ℕ) := ∃ M, Chain (operators A) ⊥ M n ∧ M < ⊤
  have h₀ : P 0 := ⟨⊥,.start (bot_closed _),bot_lt_top⟩
  let d := Nat.findGreatest P l
  obtain ⟨M,t,hm⟩ := show P d from Nat.findGreatest_spec (Nat.zero_le l) h₀
  refine ⟨M,last_sub t,hm,fun N s he ↦ ?_⟩
  by_contra hn
  have u := lt_top_iff_ne_top.mpr hn
  have hl := h _ ((t.step he s).step u (top_closed A))
  have hP : P (d+1) := ⟨N,t.step he s,u⟩
  have : d+1 ≤ d := Nat.le_findGreatest (by omega : d+1 ≤ l) hP
  omega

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

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
