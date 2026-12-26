import CombUnipotent.JInduction.Group

/-! # Counting (8.11) from the integral Weyl group through j-induction to the two-quotient -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols Paired
variable {p q : Weyl.Pair} {I J : Type} [Fintype I] [Fintype J] {l r : Bool}
open Analysis (Kind)

/-- The three possible outputs retain the actual target representation.
For the last case the target is the original chosen branch. -/
inductive Result {p q : Weyl.Pair} :
    {l r : Bool} → Input p l → Input q r → Bool → Weyl.Pair → Prop where
  | signed {l r : Bool} (A : Input p l) (B : Input q r)
      (hj : IsJ (A.intoSigned B) (MonoidHom.id _) (A.jointAction B) (A.output B) (b p + b q)) :
      Result A B true (joinRows p q)
  | strict (A : Input p false) (B : Input q false)
      (hs : (joinRows p q).2.card < (joinRows p q).1.card)
      (hj : IsJ (A.intoEven B) (even _).subtype (A.jointAction B) (down (A.output B)) (b p + b q)) :
      Result A B false (joinRows p q)
  | keep (A : Input p false) (B : Input q false) (hq : q = (⊥,⊥))
      (hj : IsJ (MonoidHom.fst A.G B.G) A.incl (A.jointAction B) A.action (b p + b q)) :
      Result A B false p

theorem result (A : Input p l) (B : Input q r) (full : Bool)
    (h : full = false → l = false ∧ r = false ∧
      ((joinRows p q).2.card < (joinRows p q).1.card ∨ q = (⊥,⊥))) :
    Result A B full (joinRows p q) := by
  cases full with
  | true => exact .signed A B (A.signed_j B)
  | false =>
    obtain ⟨rfl,rfl,hq⟩ := h rfl
    rcases hq with ht|he
    · exact .strict A B ht (A.even_j B ht)
    · have he' : joinRows p q = p := by rw [he, empty_join]
      rw [he']
      exact .keep A B he (A.identity_j B he)

def ambientFull : Kind → Bool
  | .D | .Dstar => false
  | _ => true

theorem ambient_group (I : Type) [Fintype I] (s : Kind) :
    Roots.weyl I (Roots.ambient (.classical s)) =
      if ambientFull s then ⊤ else even I := by
  cases s <;> rfl

variable {xs : DualPart} {s : Kind}

theorem even_cases (h : DualOrbit xs (root s)) (ht : ambientFull s = false) :
    Bad.odd s = false ∧ fullGroup (root s) = false ∧
      ((joinRows (badPair h) (goodPair xs s)).2.card < (joinRows (badPair h) (goodPair xs s)).1.card ∨
        goodPair xs s = (⊥,⊥)) := by
  have hb : Bad.odd s = false := by cases s <;> first | rfl | contradiction
  have hd : root s = .D := by cases s <;> first | rfl | contradiction
  refine ⟨hb, by rw [hd]; rfl, ?_⟩
  have hg : OrbitInput (good xs s) .D := hd ▸ h.good
  by_cases hn : good xs s = []
  · right
    rw [goodPair, hd, hn]
    exact D_empty (hn ▸ hg) (trivialSelection _ _)
  · left
    exact strict_join (bad_equal h hb) (by rw [goodPair, hd]; exact strict_D hg hn)

theorem j_special (h : DualOrbit xs (root s)) (i : Branch) :
    Result (badInput h i) (goodInput h) (ambientFull s) (springerPair h) := by
  rw [← joined_special h]
  exact result _ _ _ (even_cases h)

/-- A single statement connecting the two calculations for Proposition 8.3.
The interpretation of the two-quotient as geometric Springer correspondence
is the classical input. The finite group induction and polynomial degrees
are proved here. -/
theorem eq_8_11 (h : DualOrbit xs (root s)) (i : Branch) :
    IsSpecial (specialLabel h i) xs s i ∧
    BranchTests h i (badPair h) (goodPair xs s) ∧
    (∃ (u : (badInput h i).K ≃ (Bpart xs s).I) (v : (goodInput h).K ≃ (Gpart xs s).I),
      ((rename (sumCongr u v)).comp ((badInput h i).intoSigned (goodInput h))).range =
        Roots.integralW (Roots.ambient (.classical s)) (infinitesimal xs s)) ∧
    Result (badInput h i) (goodInput h) (ambientFull s) (springerPair h) ∧
    TwoQuotient (root s) (bvFull xs (root s)) (springerPair h) := by
  refine ⟨?_, joint_branches h i (special_joint h), integral_image h i,
    j_special h i, (springer_iff h).mpr rfl⟩
  let w := trivialSelection (good xs s) (root s)
  exact ⟨allChains h w, label_eq h i w, (special_exact h i _).mpr (label_eq h i w)⟩

end BMSZ.Counting.JInduction
