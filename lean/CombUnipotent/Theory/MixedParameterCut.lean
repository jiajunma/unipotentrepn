import CombUnipotent.Theory.MixedParameterPaper

/-! # The two ideal choices on the bounded irreducible constituents -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Analysis.SectionTen TypeAPacket

variable {D : LocalData} {S : Stage} {s : Kind} {z : Signs}
  {T : Tower} {C : Charts T} {u : Position C S s z}
  {P : Central.Parameters D S} {H : Type} [Group H] {B : P.F.Action H}

/-- On the real orthogonal group an element interchanges the two
maximal ideals. In all other ordinary cases the two ideals coincide. -/
theorem single (h : DualOrbit S.rows (root s)) (c : P.Chart B u) (A : P.Action)
    (hn : ¬Exceptional S.rows s) : SingleIdeal S := by
  have e := c.ordinary_ideal hn
  by_cases hw : P.χ P.F.w = 0
  · exact Central.Parameters.singular e hw
  have hd (hx : S.sig.kind = .D ∨ S.sig.kind = .Dstar) : S.rows.sum % 2 = 0 := by
    rw [u.kind] at hx
    rcases hx with rfl | rfl <;> exact h.size
  obtain ⟨hk,hp,hb⟩ := (P.split hd).mp hw
  rcases hk with ht|ht
  · exact A.single e ht hp hw
  have hs := u.kind.symm.trans ht
  exact (hn ⟨hs,hp,by rw [hs]; exact hb⟩).elim

variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

/-- For a very even quaternionic parameter, the count for the
opposite sign suffices. We need neither branch I nor induction. -/
theorem oriented_empty (o : Connected D (C.Unip S.rows s z) S.rows s z .II)
    (he : Exceptional S.rows s) : IsEmpty (C.Unip S.rows s z) :=
  o.empty o.valid.1 (mt (unique_relevant (i := .II) o.valid.1 o.valid.2 he).mp (by decide))

/-- This calculation precedes the parabolic comparison. In particular it
does not use a composition series or a packet count on the first chart. -/
theorem determines (h : DualOrbit S.rows (root s)) (c : P.Chart B u) (A : P.Action)
    {a : T.A} (q : u.Regular a) (ha : T.Irr s z a)
    (hg : Genuine S.native.defining (u.action a)) (hi : (P.ideal : Set S.R) ⊆ annihilator q.d) :
    annihilator q.d = S.ideal := by
  by_cases he : Exceptional S.rows s
  · obtain ⟨⟨I,e,hm⟩,J,C',v,hj,hv,ho⟩ := c.oriented he
    have ei : I = P.left := (P.duflo _).unique hm (maximal_spec P.duflo _)
    have ej : J = P.right := (P.duflo _).unique hj (maximal_spec P.duflo _)
    subst I J
    have hn := oriented_empty ho he
    have hk := u.kind.trans he.1
    have hd : S.rows.sum % 2 = 0 := by
      have hw := h.size
      rw [he.1] at hw
      exact hw
    have hw : P.χ P.F.w ≠ 0 := (P.split (fun _ ↦ hd)).mpr
      ⟨.inr hk,he.2.1,by have ht := he.2.2; rw [he.1] at ht; exact ht⟩
    let p := A.oriented e hk hw v hv
    rcases (p.union_action q ha).mp hi with e'|e'
    · rw [← Annihilator.coe,e']
      exact e.symm
    · exact (hn.false ⟨a,(p.second_iff q).mpr ⟨ha,hg,e'⟩⟩).elim
  rw [← c.ordinary_ideal he] at hi
  exact (q.single ha (single h c A he)).mp hi

end BMSZ.Theory.MixedParameter
