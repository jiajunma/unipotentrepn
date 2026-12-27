import CombUnipotent.Continuation.Coordinates

/-! # An explicit injection on the weight stabilizer and the product trace -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

variable {xs : DualPart} {s : Kind} {G H L : Type} [Group G] [Group H]
  [Finite G] [Finite H] [Fintype L] {φ : H →* G}

def sample {c : Component} {p : Pair} (hp : Ranked c p) (u : Bool) (a : Branch) : Test where
  K := c.subgroup
  W := factorGroup c
  φ := put c
  rep := atom hp u a

theorem Test.SameTrace.trans {X Y Z : Test} (h : X.SameTrace Y) (k : Y.SameTrace Z) :
    X.SameTrace Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨e.trans d,fun x ↦ (he x).trans (hd (e x))⟩

theorem Test.SameTrace.prod {X Y Z W : Test} (h : X.SameTrace Z) (k : Y.SameTrace W) :
    (X.prod Y).SameTrace (Z.prod W) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := k
  refine ⟨e.prodCongr d,?_⟩
  rintro ⟨x,y⟩
  change (outer X.action Y.action).character (X.φ x,Y.φ y) =
    (outer Z.action W.action).character (Z.φ (e x),W.φ (d y))
  rw [char_outer,char_outer,he,hd]

namespace Coordinates
variable (D : Coordinates φ xs s) (S : Resolution G L) (i : Branch)
variable (l : L) {p q : Pair} {a b : Branch}
  (hp : Ranked (Bpart xs s) p) (hq : Ranked (Gpart xs s) q)
  (he : D.code S i l = name xs s p q a b)

omit [Finite G] [Finite H] in
theorem restrict_eq (k : H) :
    D.ambient.symm (put (Bpart xs s) (D.stabilizer k).1,put (Gpart xs s) (D.stabilizer k).2)
      = φ k := D.ambient.symm_apply_eq.mpr (D.square k).symm

include he in
theorem sample_trace :
    (standard S φ l).SameTrace
      ((sample hp (changed xs s i) a).prod (sample hq false b)) := by
  refine ⟨D.stabilizer.toEquiv,fun k ↦ ?_⟩
  have hu := (D.code_iff S i l hp hq a b).mp he
  exact (congrArg (S.action l).character (D.restrict_eq k).symm).trans
    (congrFun hu (put _ (D.stabilizer k).1,put _ (D.stabilizer k).2))

omit [Finite H] in
include he in
theorem into_stock : 0 < finrank ℂ
    ((D.pull S l).IntertwiningMap (outer (stock hp) (stock hq))) := by
  rw [hom_symm,hom_same_char _ _ _ ((D.code_iff S i l hp hq a b).mp he),hom_symm]
  exact item_in hp hq _ _ _ _

include he in
theorem embeds :
    (standard S φ l).Embeds ((whole _ p hp).prod (whole _ q hq)) := by
  have := finrank_pos_iff.mp (D.into_stock S i l hp hq he)
  have := D.pull_simple S l
  obtain ⟨f,hf⟩ := exists_ne
    (0 : (D.pull S l).IntertwiningMap (outer (stock hp) (stock hq)))
  refine ⟨D.stabilizer,⟨f.toLinearMap,?_⟩,(IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩
  intro k
  have hk := f.isIntertwining' (put _ (D.stabilizer k).1,put _ (D.stabilizer k).2)
  exact (congrArg (fun z ↦ f.toLinearMap ∘ₗ (S.action l) z) (D.restrict_eq k).symm).trans hk

end Coordinates

end BMSZ.Counting.Continuation
