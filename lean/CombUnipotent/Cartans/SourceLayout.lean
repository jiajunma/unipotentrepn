import CombUnipotent.Cartans.Sources

/-! # From the grouped inducing characters to the complete array of Cartan tests -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H L : Type} [Group G] [Group H] {φ : H →* G} [Finite G] [Fintype L]
  {xs : DualPart} {s : Kind} {z : Signs} (h : DualOrbit xs (root s)) (i : Branch)

def sourceKey (hf : Fits xs s z) (u : Choices xs s) :
    SourceIndex s (reduced xs s z) ≃ (table h i z u).K :=
  Equiv.cast (by rw [table,ite_eq_left hf]; exact index_eq _ _ _ _ _ _)

theorem sourceKey_compat (hf : Fits xs s z) (u : Choices xs s) (k : SourceIndex s (reduced xs s z)) :
    identifyIndex h i z u (sourceKey h i hf (trivialSelection _ _) k) = sourceKey h i hf u k := by
  simp only [identifyIndex,sourceKey,Equiv.cast_apply,cast_cast]

theorem entry_of_eq {A B : Blocks} (he : A = B) {K : Type}
    (ha : K = A.K) (hb : K = B.K) (k : K) : A.entry (cast ha k) = B.entry (cast hb k) := by
  subst B
  rfl

theorem source_table (hf : Fits xs s z) (u : Choices xs s) (k : SourceIndex s (reduced xs s z)) :
    Matches (selectedRep h i u) (sources h i (reduced xs s z) k)
      ((table h i z u).entry (sourceKey h i hf u k)) := by
  have he : table h i z u =
      pieces (badDiagram h) s (rightPair u) i (goodBranch (good xs s)) (reduced xs s z) :=
    ite_eq_left hf
  unfold sourceKey
  rw [Equiv.cast_apply,entry_of_eq he _ (index_eq _ _ _ _ _ _)]
  exact sources_match h i _ u k

namespace OrbitTable
variable (T : OrbitTable G) (D : Coordinates φ xs s)

/-- A single grouping of the cross-action orbits with the prescribed
Cartan inducing characters. Only the group identification is used. -/
def Sources (e : G ≃* integralPair xs s) (h : DualOrbit xs (root s)) (i : Branch) (z : Signs) : Prop :=
  if Fits xs s z then
    ∃ π : T.C → SourceIndex s (reduced xs s z), ∀ k g,
      (∑ c with π c = k, T.term c g) = sources h i (reduced xs s z) k (e g)
  else IsEmpty T.C

theorem Sources.layout {T : OrbitTable G} {D : Coordinates φ xs s} (S : Resolution G L)
    (hs : T.Sources D.ambient h i z) : T.Layout S (D.code S i) h i z := by
  by_cases hf : Fits xs s z
  · rw [Sources,ite_eq_left hf] at hs
    obtain ⟨π,hπ⟩ := hs
    refine ⟨sourceKey h i hf (trivialSelection _ _) ∘ π,?_⟩
    intro l u hl k
    obtain ⟨k,rfl⟩ := (sourceKey h i hf u).surjective k
    refine Matches.transfer D.ambient (source_table h i hf u k) ?_ ?_
    · intro g
      simp only [groupAt,Function.comp_apply,sourceKey_compat,
        (sourceKey h i hf u).injective.eq_iff]
      exact hπ k g
    · intro g
      have he := selected_char h i D S l u hl
      exact (congrArg (S.action l).character (D.ambient.symm_apply_apply g).symm).trans
        (congrFun he (D.ambient g))
  · rw [Sources,ite_eq_right hf] at hs
    refine ⟨isEmptyElim,?_⟩
    intro l u hl k
    rw [table,ite_eq_right hf] at k
    exact Empty.elim k

end OrbitTable

end BMSZ.Counting.Cartans
