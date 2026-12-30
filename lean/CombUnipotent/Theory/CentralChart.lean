import CombUnipotent.Theory.CentralQuaternionic

/-! # A chart over the invariant central character and the ideal of (2.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket

namespace Central.Parameters

variable {D : LocalData} {S : Stage} {s : Kind} {z : Signs}
    {T : Tower} {C : Charts T} {u : Position C S s z}
    {P : Parameters D S} {H : Type} [Group H] {B : P.F.Action H}
    {K : TwoSidedIdeal S.R}

/-- The central equations defining the chart. In the exceptional
quaternionic case the chart uses the first central character. The
other character is counted on the same group, with unchanged paths. -/
structure Chart (P : Parameters D S) (B : P.F.Action H)
    (u : Position C S s z) : Prop where
  ordinary : ¬Exceptional S.rows s →
    ∃ I : TwoSidedIdeal S.R, S.ideal = I ∧ Maximal (B.Admissible P.χ) I
  oriented : Exceptional S.rows s →
    (∃ I : TwoSidedIdeal S.R, S.ideal = I ∧ IsCoatom I ∧ Over P.χ I) ∧
    ∃ (J : TwoSidedIdeal S.R) (C' : Charts T) (v : Position C' (Position.withIdeal S J) s z),
      (IsCoatom J ∧ Over (P.F.other P.χ) J) ∧ (∀ g : S.G, v.group g = u.group g) ∧
        Connected D (C'.Unip S.rows s z) S.rows s z .II

namespace Chart
variable (c : Chart P B u)
include c

theorem ordinary_ideal (hn : ¬Exceptional S.rows s) : S.ideal = P.ideal := by
  obtain ⟨I,hi,hm⟩ := c.ordinary hn
  rw [hi,(P.equation _ B).mp hm]
  rfl

theorem full (A : P.Action) (h : DualOrbit S.rows (root s))
    (first : s = .Dstar → Connected D (C.Unip S.rows s z) S.rows s z .I)
    (hk : Maximal (B.Admissible P.χ) K) : FullIdeal D u K := by
  have hd (e : S.sig.kind = .D ∨ S.sig.kind = .Dstar) : S.rows.sum % 2 = 0 := by
    rw [u.kind] at e
    rcases e with rfl | rfl <;> exact h.size
  have ek : K = P.ideal := (P.equation _ B).mp hk
  rw [ek]
  by_cases he : Exceptional S.rows s
  · obtain ⟨⟨I,hi,hm⟩,J,C',v,hj,hv,ho⟩ := c.oriented he
    have ei : I = P.left := (P.duflo _).unique hm (maximal_spec _ _)
    have ej : J = P.right := (P.duflo _).unique hj (maximal_spec _ _)
    subst I J
    exact A.exceptional hi (hd (.inr (u.kind.trans he.1))) ⟨he,first he.1,ho⟩ v hv
  · exact A.nonexceptional (c.ordinary_ideal he) hd he

end Chart
end Central.Parameters

end BMSZ.Theory
