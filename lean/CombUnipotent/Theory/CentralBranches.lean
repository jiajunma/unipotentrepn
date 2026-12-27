import CombUnipotent.Theory.CentralAction

/-! # Connect the real adjoint action to the packet in (2.2) -/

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

variable {D : LocalData} {S : Stage} {P : Parameters D S}
    {s : Kind} {z : Signs} {T : Tower} {C C' : Charts T}
    {u : Position C S s z} [LocalAssumptions D]

namespace Action
variable (A : Action P)

include A in
theorem nonexceptional (he : S.ideal = P.ideal)
    (hd : S.sig.kind = .D ∨ S.sig.kind = .Dstar → S.rows.sum % 2 = 0)
    (hn : ¬Exceptional S.rows s) : FullIdeal D u P.ideal := by
  rw [← he]
  apply FullIdeal.single
  by_cases hw : P.χ P.F.w = 0
  · exact singular he hw
  obtain ⟨hk,hp,hb⟩ := (P.split hd).mp hw
  rcases hk with ht|ht
  · exact A.single he ht hp hw
  apply (hn _).elim
  have hs := u.kind.symm.trans ht
  exact ⟨hs,hp,by rw [hs]; exact hb⟩

def oriented (he : S.ideal = P.left) (hk : S.sig.kind = .Dstar)
    (hw : P.χ P.F.w ≠ 0) (v : Position C' (Position.withIdeal S P.right) s z)
    (hv : ∀ g : S.G, v.group g = u.group g) : u.FixedPair C' where
  I := P.left
  J := P.right
  first := he
  left := P.left_max
  right := P.right_max
  distinct := P.different hw
  second := v
  agree := hv
  stable g := ⟨A.adj g,A.preserves (det_star hk g)⟩

include A in
theorem exceptional (he : S.ideal = P.left)
    (hd : S.rows.sum % 2 = 0) (o : OrientedPair D C C' S.rows s z)
    (v : Position C' (Position.withIdeal S P.right) s z)
    (hv : ∀ g : S.G, v.group g = u.group g) : FullIdeal D u P.ideal := by
  obtain ⟨hk,hne,hg⟩ := o.exceptional
  have h := u.kind.trans hk
  have hw : P.χ P.F.w ≠ 0 := (P.split (fun _ ↦ hd)).mpr
    ⟨.inr h,hne,by rw [hk] at hg; exact hg⟩
  exact .fixed (A.oriented he h hw v hv) o

end Action
end Central.Parameters

end BMSZ.Theory
