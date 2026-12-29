import CombUnipotent.Cartans.PacketSourceDegree
import CombUnipotent.Cartans.PacketSourceReturn

/-! # Special representations and the order on the highest weight double cells -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit

open Module Representation Wall Finset Wreath SignedPerm OAI.Saxl

variable {P : Packet} {D : P.Rows}

abbrev headLabel (D : P.Rows) := D.highest.order.label

abbrev generatedRight (D : P.Rows) (k : Vertex D) :=
  Wall.highest (lhs (realize D.highest.Y)) (rightAction D) D.highest.c k

/-- Reading (3.20) on the packet. The converse is already present in
`DoubleOrder`. The special labels and lowest degrees are the classical
Joseph and Barbasch--Vogan statements of Proposition 3.22. -/
structure Cells (D : P.Rows) where
  read (l m : P.L) : P.family l ≤ P.family m →
    ∃ k t : Vertex D, P.res.mult (block D k.1) l ≠ 0 ∧
      P.res.mult (block D t.1) m ≠ 0 ∧ reach (realize D.highest.Y) D.highest.c k t
  unique (z : D.highest.C) (l : P.L) : P.special l →
    P.family l = P.family (headLabel D z) → l = headLabel D z
  fake : P.L → ℕ
  lowest (k : Vertex D) (l : P.L) : P.res.mult (generatedRight D k) l ≠ 0 →
    l = headLabel D k.1 ∨ fake (headLabel D k.1) < fake l
  graph : ∀ z, Graph P.simple P.ε (block D z) (D.highest.K z)
  basis (z) : (graph z).b = D.highest.d z
  left : D.highest.C → Type
  [finite (z) : Fintype (left z)]
  goldie (z) : Goldie (graph z) (P.res.action (headLabel D z)) (left z)
  fjmn (z w) : Set.range (graph z).descent = Set.range (graph w).descent → z = w
  sign : P.L → P.L
  act (l) : (P.res.action (sign l)).Equiv (twist P.ε (P.res.action l))
  stable (l) : P.special l → P.special (sign l)
  reverse (l m) : P.family l ≤ P.family m → P.family (sign m) ≤ P.family (sign l)
  symbol (l p q a b) : P.code l = name P.xs P.s p q a b → ∀ z,
    P.family (sign l) = P.family (headLabel D z) →
      score P p q = 2 * (fake (headLabel D z) : ℤ)

attribute [instance] Cells.finite

namespace Cells

variable (C : Cells D)

include C in
theorem complete : Out.Complete D := by
  intro l
  obtain ⟨k,_,hk,_⟩ := C.read l l le_rfl
  exact ⟨k.1,hk⟩

include C in
theorem cover (l : P.L) : ∃ z, P.family l = P.family (headLabel D z) := by
  obtain ⟨z,hz⟩ := C.complete l
  exact ⟨z,(D.highest.order.covers z l hz).symm⟩

include C in
theorem head (l : P.L) (hl : P.special l) : ∃ z, l = headLabel D z := by
  obtain ⟨z,hz⟩ := C.cover l
  exact ⟨z,C.unique z l hl hz⟩

include C in
theorem separate (l m : P.L) (hl : P.special l) (hm : P.special m)
    (ht : tau P.simple P.ε (P.res.action l) = tau P.simple P.ε (P.res.action m)) :
    l = m := by
  obtain ⟨z,rfl⟩ := C.head l hl
  obtain ⟨w,rfl⟩ := C.head m hm
  rw [(C.goldie z).lem_3_36,(C.goldie w).lem_3_36] at ht
  exact congrArg (headLabel D) (C.fjmn z w ht)

include C in
theorem quadratic (g : P.G) : P.ε g * P.ε g = 1 := by
  obtain ⟨l,_⟩ := attained P
  obtain ⟨z,_⟩ := C.cover l
  refine Cartans.OrbitTable.generators_induction D.highest.comparison.walls.generates
    (fun u ↦ P.ε u * P.ε u = 1) ?_ ?_ ?_ g
  · rintro _ ⟨j,rfl⟩
    rw [(C.graph z).sign]
    simp
  · simp
  · intro u v hu hv
    rw [map_mul,mul_mul_mul_comm,hu,hv,one_mul]

theorem twice_sign : Function.Involutive C.sign := by
  intro l
  apply distinct_index P.res
  funext g
  rw [char_iso (C.act _),char_twist,char_iso (C.act _),char_twist,← mul_assoc,C.quadratic,one_mul]

/-- Starting with the double cell descent sets, rather than assuming
separation for the special characters of the packet. -/
def families : Families P.res P.simple P.ε P.Ω where
  quadratic := C.quadratic
  sign := C.sign
  act := C.act
  twice := C.twice_sign
  special := P.special
  stable := C.stable
  distinguish := C.separate
  family := P.family
  reverse_order := C.reverse

/-- Reachability really puts each constituent of the later cell in
the basal span generated at the earlier one. -/
theorem occurs_above (k t : Vertex D) (l : P.L)
    (h : reach (realize D.highest.Y) D.highest.c k t)
    (hm : P.res.mult (block D t.1) l ≠ 0) : P.res.mult (generatedRight D k) l ≠ 0 := by
  let R := D.highest.order.rows
  let u : {z // R.after k z} := ⟨t.1,(R.after_iff _ _).mpr h⟩
  unfold generatedRight rightAction
  rw [(R.filtration D.highest.order.generates k).mult P.res l]
  exact ne_of_gt (sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u,mem_univ _,Nat.pos_of_ne_zero hm⟩)

/-- Strict increase of fake degree along comparable special labels. -/
theorem strict (l m : P.L) (hl : P.special l) (h : P.family l < P.family m) :
    C.fake l < C.fake m := by
  obtain ⟨k,t,hk,ht,hkt⟩ := C.read l m h.le
  have e := C.unique k.1 l hl (D.highest.order.covers _ _ hk).symm
  rw [e] at h ⊢
  exact (C.lowest k m (occurs_above k t m hkt ht)).resolve_left
    (fun he ↦ h.ne (congrArg P.family he.symm))

include C in
/-- The symbol value reverses the order because the labels are taken
after, and the symbols before, the final sign twist. -/
theorem compare {l m : P.L} {p q u v : Pair} {a b c d : Branch}
    (hl : P.code l = name P.xs P.s p q a b) (hm : P.code m = name P.xs P.s u v c d)
    (h : P.family l ≤ P.family m) :
    score P u v ≤ score P p q ∧
      (score P p q = score P u v ↔ P.family l = P.family m) := by
  obtain ⟨z,hz⟩ := C.cover (C.sign l)
  obtain ⟨w,hw⟩ := C.cover (C.sign m)
  have hd := C.reverse l m h
  rw [hz,hw] at hd
  rw [C.symbol _ _ _ _ _ hl z hz,C.symbol _ _ _ _ _ hm w hw]
  rcases hd.eq_or_lt with he|he
  · have eq := C.unique z (headLabel D w) (D.highest.order.distinguished w) he
    have h' := C.reverse (C.sign l) (C.sign m) (hz.trans (he.symm.trans hw.symm)).le
    rw [C.twice_sign,C.twice_sign] at h'
    rw [eq]
    exact ⟨le_rfl,iff_of_true rfl (le_antisymm h h')⟩
  · have hf := C.strict (headLabel D w) (headLabel D z) (D.highest.order.distinguished w) he
    have hn : P.family l ≠ P.family m := by
      intro hh
      have h' := C.reverse _ _ hh.ge
      rw [hz,hw] at h'
      exact he.not_ge h'
    exact ⟨by omega,iff_of_false (by omega) hn⟩

end Cells

end BMSZ.Theory.Packet.Source
