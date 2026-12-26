import CombUnipotent.JInduction.Empty

/-! # Matching the two input groups with the integral Weyl subgroup of the neutral spectrum -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols Paired
variable {p q : Weyl.Pair} {I J : Type} [Fintype I] [Fintype J] {l r : Bool}
open Analysis (Kind)
variable {xs : DualPart} {s : Kind}

abbrev badPair (h : DualOrbit xs (root s)) := Bad.shapes (badDiagram h)
abbrev goodPair (xs : DualPart) (s : Kind) := shapes (good xs s) (root s) ∅

def badInput (h : DualOrbit xs (root s)) (i : Branch) :=
  Input.atLabel (badPair h) (Bad.odd s) i fun ho ↦ Or.inl (bad_equal h ho)

def goodInput (h : DualOrbit xs (root s)) :=
  Input.atLabel (goodPair xs s) (fullGroup (root s)) (goodBranch (good xs s))
    fun ho ↦ special_oriented h.good ho

theorem special_joint (h : DualOrbit xs (root s)) :
    Symbols.joint (Bpart xs s) (Gpart xs s) (badPair h) (goodPair xs s) = 1 :=
  (joint_value h _ _).trans (ite_eq_left
    ⟨rfl,trivialSelection _ _,(tag_eq _ .I _ _).mp rfl⟩)

theorem input_ranks (h : DualOrbit xs (root s)) (i : Branch) :
    Fintype.card (badInput h i).K = Fintype.card (Bpart xs s).I ∧
      Fintype.card (goodInput h).K = Fintype.card (Gpart xs s).I := by
  rw [Input.card, Input.card]
  have hj := special_joint h
  unfold Symbols.joint at hj
  split at hj
  · next he => exact ⟨he.1,he.2.1⟩
  · contradiction

namespace Input

theorem rename_image (A : Input p l) (e : A.K ≃ I) (g : SignedPerm I) :
    g ∈ Set.range ((rename e).comp A.incl) ↔ l = true ∨ parity g = 1 := by
  obtain ⟨g,rfl⟩ := (signedCongr e).surjective g
  change rename e g ∈ Set.range ((rename e).comp A.incl) ↔ l = true ∨ parity (rename e g) = 1
  rw [parity_rename, ← A.image]
  exact ⟨by rintro ⟨x,hx⟩; exact ⟨x,(signedCongr e).injective hx⟩,
    by rintro ⟨x,rfl⟩; exact ⟨x,rfl⟩⟩

omit [Fintype I] [Fintype J] in
theorem rename_joint (A : Input p l) (B : Input q r) (u : A.K ≃ I) (v : B.K ≃ J)
    (x : A.G × B.G) :
    rename (sumCongr u v) (A.intoSigned B x) =
      Roots.blocks (rename u (A.incl x.1),rename v (B.incl x.2)) := by
  let f := sumCongr u v
  change rename f (Roots.blocks (A.incl x.1,B.incl x.2)) = _
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨i|j,rfl⟩ := f.surjective k
  all_goals
    first | rw [rename_perm] | rw [rename_sign]
    simp [f]

theorem range_blocks (A : Input p l) (B : Input q r) (u : A.K ≃ I) (v : B.K ≃ J)
    (a c : Roots.Dynkin)
    (ha : ∀ g : SignedPerm I, g ∈ Roots.weyl I a ↔ l = true ∨ parity g = 1)
    (hc : ∀ g : SignedPerm J, g ∈ Roots.weyl J c ↔ r = true ∨ parity g = 1) :
    ((rename (sumCongr u v)).comp (A.intoSigned B)).range = Roots.product I J a c := by
  ext g
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    rw [MonoidHom.comp_apply, rename_joint, Roots.blocks_mem, ha, hc,
      ← A.rename_image u, ← B.rename_image v]
    exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    obtain ⟨g,rfl⟩ := (A.rename_image u x).mpr ((ha x).mp hx)
    obtain ⟨h,rfl⟩ := (B.rename_image v y).mpr ((hc y).mp hy)
    exact ⟨(g,h), A.rename_joint B u v _⟩

end Input

/-- In neutral-weight coordinates the actual input map has exactly the root-generated image. -/
theorem integral_image (h : DualOrbit xs (root s)) (i : Branch) :
    ∃ (u : (badInput h i).K ≃ (Bpart xs s).I) (v : (goodInput h).K ≃ (Gpart xs s).I),
      ((rename (sumCongr u v)).comp ((badInput h i).intoSigned (goodInput h))).range =
        Roots.integralW (Roots.ambient (.classical s)) (infinitesimal xs s) := by
  obtain ⟨hb,hg⟩ := input_ranks h i
  refine ⟨Fintype.equivOfCardEq hb, Fintype.equivOfCardEq hg, ?_⟩
  rw [integral_group]
  apply Input.range_blocks
  all_goals
    intro g
    cases s <;> simp [Roots.weyl, Roots.badType, Roots.goodIntegral, Roots.ambient,
      Bad.odd, root, oddRows, fullGroup, mem_even]

end BMSZ.Counting.JInduction
