import CombUnipotent.Theory.DistributionBranching
import CombUnipotent.Theory.InductionFactors
import CombUnipotent.Theory.DistributionFiltration

/-! # Support of a connected principal constituent from the full orbit bound -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open CharacterSpace
open Langlands (pull)
namespace CharacterSpace
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {T : Tower} {s : Kind} {z : Signs}
    {G : Type} [Group G] {A : CharacterSpace G} {I : Type} {b : A.Block I}
    {X : Action G} {C : Charts T} {S : Stage} {u : Position C S s z}
    {a : T.A} {J : Set I}

/-- Transfer the bound from the full induction to one branch of its
restriction. Only the individual irreducible restrictions are tested. -/
theorem Reading.excludes (r : Reading T s z A) (hA : A ∈ D.characters G)
    (j : u.SmoothBlock) (ha : a ∈ T.cw s z) (hb : u.BoundedClass (j.reg a ha))
    (eval : r.trace (T.rep s z a) = A.trace X) {w : I →₀ ℕ} (occ : A.Filtration b.π X w)
    (i : I) (excluded : ∀ y : C.Unip S.rows s z,
      (r.coordinates b hA).read (T.rep s z y.val) i = 0) : w i = 0 := by
  obtain ⟨v,hf,_⟩ := j.factors ha hb
  have e : r.trace (T.rep s z a) = b.expand (complexify w) :=
    eval.trans (occ.character hA)
  have h := r.coefficient b hA e i
  rw [(r.coordinates b hA).on_packet hf ((r.coordinates b hA).cw ha)] at h
  have hz : (complexify w) i = 0 :=
    h.symm.trans (Finset.sum_eq_zero fun y _ ↦ by simp only [excluded,mul_zero])
  simpa only [complexify_apply,Nat.cast_eq_zero] using hz

theorem Reading.support (r : Reading T s z A) (hA : A ∈ D.characters G)
    (j : u.SmoothBlock) (ha : a ∈ T.cw s z) (hb : u.BoundedClass (j.reg a ha))
    (eval : r.trace (T.rep s z a) = A.trace X) {w : I →₀ ℕ} (occ : A.Filtration b.π X w)
    {V : Type} (v : V ↪ I) (rel : C.Unip S.rows s z → V → Prop)
    (branch : ∀ y : C.Unip S.rows s z, Branching b v rel y (r.trace (T.rep s z y.val))) :
    ∀ i ∈ w.support, i ∈ Set.range v := by
  intro i hi
  by_contra hn
  refine Finsupp.mem_support_iff.mp hi (r.excludes hA j ha hb eval occ i ?_)
  intro y
  obtain ⟨m,e,f⟩ := branch y
  rw [r.coefficient b hA e,f,ite_eq_right]
  rintro ⟨l,_,hl⟩
  exact hn ⟨l,hl⟩

end CharacterSpace

end BMSZ.Theory
