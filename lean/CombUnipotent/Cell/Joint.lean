import CombUnipotent.Cell.Branches

/-! # The simultaneous stabilizer multiplicity in Proposition 8.3 -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open DualPart Orbit Roots
open Analysis (Kind)
variable {xs : DualPart} {s : Kind}

def joint (c d : Component) (P Q : Pair) :=
  if h : P.1.card + P.2.card = c.S.rank ∧ Q.1.card + Q.2.card = d.S.rank ∧
      c.test P ∧ d.test Q then
    inducedMultiplicity (c.subgroup.subtype.prodMap d.subgroup.subtype) 1
      (outer (Wreath.label (c.S.chart h.1) (part P.1) (part P.2))
        (Wreath.label (d.S.chart h.2.1) (part Q.1) (part Q.2)))
  else 0

theorem joint_prod (c d : Component) (P Q : Pair) :
    joint c d P Q = c.truncated P * d.truncated Q := by
  unfold joint Component.truncated Component.direct
  split
  · next h =>
    rw [ite_eq_left h.2.2.1,ite_eq_left h.2.2.2,dite_eq_left h.1,dite_eq_left h.2.1,
      ← outer_mult,pairChar_one]
  · split_ifs <;> first | exact (zero_mul _).symm | exact (mul_zero _).symm | tauto

theorem joint_value (h : DualOrbit xs (root s)) (P Q : Pair) :
    joint (Bpart xs s) (Gpart xs s) P Q =
    if Bad.shapes (badDiagram h) = P ∧ occurs (good xs s) (root s) Q then 1 else 0 := by
  rw [joint_prod,B_truncated h,G_truncated h]
  split_ifs <;> first | rfl | tauto

theorem subgroup_product (xs : DualPart) (s : Kind) :
    weightStab (ambient (.classical s)) (infinitesimal xs s) =
      ((Bpart xs s).subgroup.prod (Gpart xs s).subgroup).map blocks := by
  rw [actual_stab,Component.bad_subgroup,Component.good_subgroup]

/-- A nonempty split diagonal is tested in its own signed coordinates.
The first orientation uses (8.4) and the second uses (8.5). -/
def BranchTests (h : DualOrbit xs (root s)) (i : Branch) (P Q : Pair) :=
  (Bad.odd s = false → P.1 = P.2 → P.1.card ≠ 0 →
    ∃ r, branch (nb xs s) r = i ∧
      SplitAt (Bpart xs s) (diagram (glRaw [] (bad xs s)) (glRaw_sorted _ _)) P.1 r i) ∧
  (fullGroup (root s) = false → Q.1 = Q.2 → Q.1.card ≠ 0 →
    SplitAt (Gpart xs s) (diagram (good xs s) h.good.sorted) Q.1 0 (goodBranch (good xs s)))

theorem joint_branches (h : DualOrbit xs (root s)) (i : Branch)
    (hj : joint (Bpart xs s) (Gpart xs s) P Q = 1) : BranchTests h i P Q := by
  have hb : (Bpart xs s).truncated P = 1 := by
    rw [joint_prod,B_truncated h] at hj
    rw [B_truncated h]
    split
    · rfl
    · next he => rw [ite_eq_right he,zero_mul] at hj; contradiction
  rw [joint_prod,hb,one_mul] at hj
  exact ⟨fun ho _ hn ↦ on_bad h i P hb ho hn,on_good h.good Q hj⟩

/-- Support defined from the simultaneous induced Hom dimension and
the tests against each of the two irreducible diagonal constituents. -/
def DirectSupport (h : DualOrbit xs (root s)) (i : Branch) : Set Labels :=
  {l | ∃ P Q, joint (Bpart xs s) (Gpart xs s) P Q = 1 ∧ BranchTests h i P Q ∧
    encode xs s i (P,Q) = l}

theorem direct_parameter (h : DualOrbit xs (root s)) (i : Branch) (l : Labels) :
    l ∈ DirectSupport h i ↔ ∃ w, parameter h i w = l := by
  constructor
  · rintro ⟨P,Q,hj,_,rfl⟩
    rw [joint_value h] at hj
    split at hj
    · next he =>
      obtain ⟨rfl,w,hw⟩ := he
      exact ⟨w,Prod.ext rfl ((tag_eq _ _ _ _).mpr hw)⟩
    · contradiction
  · rintro ⟨w,rfl⟩
    have he : occurs (good xs s) (root s) (shapes (good xs s) (root s) w.val) :=
      ⟨w,(tag_eq _ i _ _).mp rfl⟩
    have hj := (joint_value h _ _).trans (ite_eq_left ⟨rfl,he⟩)
    exact ⟨_,_,hj,joint_branches h i hj,rfl⟩

theorem direct_support (h : DualOrbit xs (root s)) (i : Branch) :
    DirectSupport h i = Support xs s i := by
  ext l
  rw [direct_parameter]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨allChains h w,label_eq h i w⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨w,rfl⟩ := (allChains h).surjective x
    exact ⟨w,(label_eq h i w).symm⟩

def directCell (h : DualOrbit xs (root s)) (i : Branch) :
    Abar (good xs s) (root s) ≃ DirectSupport h i :=
  (prop_8_3 h i).trans (Equiv.subtypeEquiv (Equiv.refl _) (by intro l; rw [direct_support]; rfl))

theorem directCell_apply (h : DualOrbit xs (root s)) (i : Branch) (w) :
    (directCell h i (Quotient.mk _ w)).val = parameter h i w := rfl

theorem special_direct (h : DualOrbit xs (root s)) (i : Branch) :
    ∃! v : DirectSupport h i, IsSpecial v.val xs s i := by
  rw [direct_support]
  exact unique_special_label h i

end

end BMSZ.Counting.Symbols
