import CombUnipotent.Cell.Supports

/-! # The precise quotient of primitive subsets and the split label convention -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open DualPart DualPart.Weyl Orbit
open Analysis (Kind)
open scoped Classical
variable {xs : DualPart} {γ : RootType} {s : Kind}

/-- The order matters for a full signed group. In the even group only a
nonempty diagonal carries a branch. -/
inductive Label where
  | ordered (p : Pair)
  | even (p : Sym2 YoungDiagram) (orientation : Option Branch)

def orientation (i : Branch) (p : Pair) :=
  if p.1 = p.2 ∧ p.1.card ≠ 0 then some i else none

def tag (full : Bool) (i : Branch) (p : Pair) :=
  if full then Label.ordered p else Label.even (forgetOrder p) (orientation i p)

theorem tag_eq (full : Bool) (i : Branch) (p q : Pair) :
    tag full i p = tag full i q ↔ SameLabel full p q := by
  cases full with
  | true => simp [tag,SameLabel]
  | false =>
    simp only [tag,SameLabel,Bool.false_eq_true,ite_false,Label.even.injEq]
    refine and_iff_left_of_imp fun hp ↦ ?_
    rcases same_unordered.mp hp with rfl|rfl
    · rfl
    by_cases he : q.1 = q.2
    · rw [show q.swap = q from Prod.ext he.symm he]
    · simp [orientation,he,Ne.symm he]

/-- Equality or translation by the full primitive set, the latter only
in the metaplectic case. -/
def Related (u v : Selected xs γ) :=
  u.val = v.val ∨ γ = .M ∧ u.val = compl xs v.val

def relations (xs : DualPart) (γ : RootType) : Setoid (Selected xs γ) where
  r := Related
  iseqv := by
    constructor
    · exact fun _ ↦ Or.inl rfl
    · intro u v he
      rcases he with h|⟨rfl,h⟩
      · exact Or.inl h.symm
      exact Or.inr ⟨rfl,by rw [h,compl_invol v.prop]⟩
    · intro u v w hu hv
      rcases hu with hu|⟨rfl,hu⟩
      · rw [Subtype.ext hu]
        exact hv
      rcases hv with hv|⟨_,hv⟩
      · exact Or.inr ⟨rfl,by rw [hu,hv]⟩
      · exact Or.inl (by rw [hu,hv,compl_invol w.prop])

abbrev Abar (xs : DualPart) (γ : RootType) := Quotient (relations xs γ)

theorem tag_iff (h : OrbitInput xs γ) (i : Branch) (u v : Selected xs γ) :
    tag (fullGroup γ) i (shapes xs γ u.val) = tag (fullGroup γ) i (shapes xs γ v.val) ↔
      Related u v := by
  rw [tag_eq,SameLabel,Related]
  cases γ with
  | Bplus | Bminus | C => simp [fullGroup,ordered_iff u.prop v.prop]
  | D => simp [fullGroup,unordered_D h u.prop v.prop]
  | M => simp [fullGroup,unordered_M h.parity u.prop v.prop]

def goodBranch (xs : DualPart) := branch (xs.sum/2) 0

abbrev Labels := Label × Label

def encode (xs : DualPart) (s : Kind) (i : Branch) (p : Pair × Pair) : Labels :=
  (tag (Bad.odd s) i p.1,tag (fullGroup (root s)) (goodBranch (good xs s)) p.2)

/-- The two outputs of the strip chains, with (8.4) as the branch
parameter and the nonnegative choice in (8.5). -/
def labelOf (i : Branch) (x : Stages xs s) :=
  encode xs s i (badEnd x.1,goodEnd x.2)

abbrev Support (xs : DualPart) (s : Kind) (i : Branch) :=
  Set.range (labelOf (xs := xs) (s := s) i)

def parameter (h : DualOrbit xs (root s)) (i : Branch) (w : Selected (good xs s) (root s)) :=
  encode xs s i (Bad.shapes (badDiagram h),shapes (good xs s) (root s) w.val)

theorem label_eq (h : DualOrbit xs (root s)) (i : Branch) (w : Selected (good xs s) (root s)) :
    labelOf i (allChains h w) = parameter h i w :=
  congrArg (encode xs s i) (allChains_end h w)

theorem parameter_iff (h : DualOrbit xs (root s)) (i : Branch)
    (u v : Selected (good xs s) (root s)) :
    parameter h i u = parameter h i v ↔ Related u v := by
  simp only [parameter,encode,Prod.mk.injEq,true_and]
  exact tag_iff h.good _ _ _

end

end BMSZ.Counting.Symbols
