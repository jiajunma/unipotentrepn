import CombUnipotent.CountingProof.Relevant

/-!
# The mixed-parity count and the finite arguments in Counting §9

The two sides of Corollary 8.7 and Theorem 2.20 are kept distinct.
All representation-theoretic inputs to the cardinality argument are explicit.
-/

namespace BMSZ.Counting
open Analysis (Kind)
open DualPart Orbit

variable {xs : DualPart} {s : Kind} {z : Signs} {i : Branch}

def badDiagram (h : DualOrbit xs (root s)) := diagram (bad xs s) h.gl_sorted

abbrev GoodIndex (xs : DualPart) (s : Kind) (z : Signs) :=
  FamilyAt (good xs s) s (reduced xs s z)

/-- The input from coherent continuation, including the empty case. -/
def Coherent (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) : Type :=
  if Relevant xs s z i then Bad.Paint (badDiagram h) s × GoodIndex xs s z else Empty

/-- The combinatorial indices of the two Levi factors. -/
abbrev Levi (h : DualOrbit xs (root s)) (z : Signs) :=
  Bad.PAP (badDiagram h) s × GoodIndex xs s z

noncomputable def leviEquiv (h : DualOrbit xs (root s)) (hr : Relevant xs s z i) :
    Coherent h z i ≃ Levi h z := by
  rw [Coherent,ite_eq_left hr]
  exact Equiv.prodCongr (Bad.glEquiv (Bad.uniform h.gl_sorted (Bad.valid_gl h))) (Equiv.refl _)

/-- The full partition, group and ordered signature suffice except in
the nonzero very even D* case. The default branch is I. -/
def mixedCount (xs : DualPart) (s : Kind) (z : Signs) (i : Branch := .I) : ℕ :=
  if Relevant xs s z i then Bad.glCount (bad xs s) s * goodCount (good xs s) s (reduced xs s z)
  else 0

theorem card_levi (h : DualOrbit xs (root s)) (z : Signs) :
    Nat.card (Levi h z) = Bad.glCount (bad xs s) s * goodCount (good xs s) s (reduced xs s z) := by
  rw [Nat.card_prod]
  exact congrArg₂ Nat.mul (Bad.card_GL h.gl_sorted (Bad.valid_gl h)) (card_family (s := s) h.good _)

theorem mixedCount_eq (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (Coherent h z i) = mixedCount xs s z i := by
  unfold mixedCount
  split
  · next hr => exact (Nat.card_congr (leviEquiv h hr)).trans (card_levi h z)
  · next hr => simp [Coherent,hr]

/-- The four alternatives after Theorem 2.20 in a single formula.
For C* and D* the first factor is always one. -/
theorem mixed_formula (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    mixedCount xs s z i =
      if Relevant xs s z i then
        Bad.glCount (bad xs s) s * (decorations (good xs s) s *
          Nat.card (SpecialAt (good xs s) s (reduced xs s z)))
      else 0 := by
  rw [card_special (s := s) (dp := good xs s) h.good]
  rfl

theorem good_only (hg : OrbitInput xs (root s)) (z : Signs) (i : Branch) :
    mixedCount xs s z i = goodCount xs s z := by
  have hgood : good xs s = xs := by
    apply List.filter_eq_self.mpr
    exact fun k hk ↦ beq_iff_eq.mpr (hg.row_mod k hk)
  have hbad : bad xs s = [] := by
    have h : xs.filter (fun x ↦ !(x%2 == (oddRows (root s)).toNat)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k hk
      simp [hg.row_mod k hk]
    rw [bad,glColumns,halfOther,h]; rfl
  have he : ¬ Exceptional xs s := by
    rintro ⟨_,hn,h⟩
    exact hn (hgood.symm.trans h)
  have hr : Relevant xs s z i := ⟨by simp [Fits,nb,hbad],fun h ↦ (he h).elim⟩
  simp [mixedCount,hr,Bad.glCount,hbad,hgood,reduced,nb,TypeA.residual]

theorem quaternionic_count (hq : quaternionic s) (hr : Relevant xs s z i) :
    mixedCount xs s z i = specialCount (good xs s) s (reduced xs s z) := by
  simp [mixedCount,hr,Bad.glCount,Bad.free,hq,goodCount,decorations]

theorem balanced_count (h : DualOrbit xs (root s)) (hz : Form xs s z)
    (hs : s = .C ∨ s = .M) (i : Branch) :
    mixedCount xs s z i =
      (∏ j ∈ Finset.range (first (bad xs s)), ((bad xs s).count (j+1) + 1)) *
        goodCount (good xs s) s (reduced xs s z) := by
  have hr : Relevant xs s z i :=
    ⟨fits_balanced h hz (by rcases hs with rfl|rfl <;> rfl),by
      rintro ⟨he,_⟩; rcases hs with rfl|rfl <;> contradiction⟩
  rw [mixedCount,ite_eq_left hr,Bad.glCount,ite_eq_left (by rcases hs with rfl|rfl <;> rfl)]

section Representatives

variable {U Ub G H : Type*} [Finite U] [Finite Ub] [Finite G] [Finite H]

/-- Injectivity and the upper bound on the bad part in Proposition 9.3. -/
theorem prop_9_3 (h : DualOrbit xs (root s)) (ind : H → Ub)
    (inj : Function.Injective ind)
    (generalLinear : Nat.card H = Nat.card (Bad.PAP (badDiagram h) s))
    (upper : Nat.card Ub ≤ Nat.card (Bad.Paint (badDiagram h) s)) :
    Function.Bijective ind := by
  apply TypeA.complete inj
  apply le_antisymm (Nat.card_le_card_of_injective ind inj)
  rw [generalLinear]
  exact upper.trans_eq (Nat.card_congr (Bad.glEquiv (Bad.uniform h.gl_sorted (Bad.valid_gl h))))

theorem prop_9_1 (h : DualOrbit xs (root s)) (hr : Relevant xs s z i) (join : Ub × G → U)
    (inj : Function.Injective join)
    (badPart : Nat.card Ub = Nat.card (Bad.Paint (badDiagram h) s))
    (goodPart : Nat.card G = Nat.card (GoodIndex xs s z))
    (coherent : Nat.card U = Nat.card (Coherent h z i)) :
    Function.Bijective join := by
  apply TypeA.complete inj
  rw [Nat.card_prod,badPart,goodPart,coherent,Coherent,ite_eq_left hr,Nat.card_prod]

/-- Theorem 2.20 when no relevant parabolic exists. -/
theorem thm_2_20_empty (h : DualOrbit xs (root s)) (hr : ¬ Relevant xs s z i)
    (coherent : Nat.card U = Nat.card (Coherent h z i)) : IsEmpty U := by
  have hz : Nat.card U = 0 := coherent.trans (by simp [Coherent,hr])
  by_contra! hn
  have := Nat.card_pos (α := U)
  omega

omit [Finite Ub] in
/-- Theorem 2.20 from (9.3), the injection (9.1), the commutative
diagram (9.5), and the known multiplicities for the three groups. -/
theorem thm_2_20 (h : DualOrbit xs (root s)) (hr : Relevant xs s z i)
    (small : H → Ub) (join : Ub × G → U) (ind : H × G → U)
    (hs : Function.Injective small) (hj : Function.Injective join)
    (commutes : ∀ x y, ind (x,y) = join (small x,y))
    (generalLinear : Nat.card H = Nat.card (Bad.PAP (badDiagram h) s))
    (goodPart : Nat.card G = Nat.card (GoodIndex xs s z))
    (coherent : Nat.card U = Nat.card (Coherent h z i)) :
    Function.Bijective ind := by
  apply TypeA.complete
  · rintro ⟨x,y⟩ ⟨x',y'⟩ he
    rw [commutes,commutes] at he
    obtain ⟨hx,hy⟩ := Prod.mk.inj (hj he)
    exact Prod.ext (hs hx) hy
  · rw [Nat.card_prod,generalLinear,goodPart,coherent,Nat.card_congr (leviEquiv h hr),Nat.card_prod]

end Representatives
end BMSZ.Counting
