import CombUnipotent.Continuation.Frames

/-! # The two charts of a stabilizer in neutral coordinates -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {xs : DualPart} {s : Kind} {i : Branch} {p q : Pair}

/-- Coordinates before imposing a choice of orientation. -/
def name (xs : DualPart) (s : Kind) (p q : Pair) (a b : Branch) : Symbols.Labels :=
  (tag (Bpart xs s).b.full a p,tag (Gpart xs s).b.full b q)

def Charts (h : DualOrbit xs (root s)) (i : Branch) (p q : Pair)
    (a b : Branch) (X Y : Test) : Prop :=
  Frame (Bpart xs s) (diagram (glRaw [] (bad xs s)) (glRaw_sorted _ _))
    (fun n ↦ branch (nb xs s) n = i) p a X ∧
  Frame (Gpart xs s) (diagram (good xs s) h.good.sorted) (· = 0) q b Y

abbrev Match (xs : DualPart) (s : Kind) (p q : Pair) :=
  (Bpart xs s).test p ∧ (Gpart xs s).test q

theorem joint_pos (hj : joint (Bpart xs s) (Gpart xs s) p q ≠ 0) :
    Ranked (Bpart xs s) p ∧ Ranked (Gpart xs s) q ∧ Match xs s p q := by
  unfold Symbols.joint at hj
  split at hj
  · assumption
  · contradiction

theorem joint_one (h : DualOrbit xs (root s))
    (hj : joint (Bpart xs s) (Gpart xs s) p q ≠ 0) :
    joint (Bpart xs s) (Gpart xs s) p q = 1 := by
  rw [joint_value h] at hj ⊢
  split at hj
  · next he => exact ite_eq_left he
  · contradiction

theorem obtain_charts (h : DualOrbit xs (root s)) (i a b : Branch)
    (hj : joint (Bpart xs s) (Gpart xs s) p q = 1) :
    ∃ X Y, Charts h i p q a b X Y ∧ (X.prod Y).mult =
      if name xs s p q a b = encode xs s i (p,q) then 1 else 0 := by
  have ⟨hp,hq,_⟩ := joint_pos (hj ▸ one_ne_zero)
  have ⟨hb,hg⟩ := joint_branches h i hj
  rw [joint_prod] at hj
  have cp : (Bpart xs s).truncated p = 1 := Nat.eq_one_of_dvd_one ⟨_,hj.symm⟩
  rw [cp,one_mul] at hj
  have cq := hj
  obtain ⟨X,hX,hx⟩ := obtain_frame (Bpart xs s)
    (diagram (glRaw [] (bad xs s)) (glRaw_sorted _ _))
    (fun n ↦ branch (nb xs s) n = i) p i a hp cp (fun hd ↦ hb hd.1 hd.2.1 hd.2.2)
  obtain ⟨Y,hY,hy⟩ := obtain_frame (Gpart xs s) (diagram (good xs s) h.good.sorted)
    (· = 0) q (goodBranch (good xs s)) b hq cq (fun hd ↦ ⟨0,rfl,hg hd.1 hd.2.1 hd.2.2⟩)
  refine ⟨X,Y,⟨hX,hY⟩,?_⟩
  rw [Test.mult_prod,hx,hy,
    show encode xs s i (p,q) = name xs s p q i (goodBranch (good xs s)) from rfl,
    name,name]
  by_cases ha : tag (Bpart xs s).b.full a p = tag (Bpart xs s).b.full i p <;> simp [ha]

end BMSZ.Counting.Continuation
