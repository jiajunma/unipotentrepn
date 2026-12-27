import CombUnipotent.Theory.CentralZero

/-! # Bad parity and the determinant twist in JAMS Proposition 12.1 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.QuotientDual Filter Topology

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a : T.A}


open FinalTwist TypeAPacket


namespace Central.Parameters
variable {D : LocalData} [LocalAssumptions D] {P : Parameters D S}

/-- Bad parity implies invariance under the determinant twist.
This is the forward construction in the proof of JAMS Proposition 12.1. -/
theorem bad_fixed (A : Action P) (hd : S.sig.kind = .D)
    (he : ∀ x ∈ S.rows, x % 2 = 0) (ha : u.Killed P.ideal a) : DetFixed u a := by
  by_cases hz : S.rows = []
  · exact zero_fixed hd hz
  have hsum : S.rows.sum % 2 = 0 := by
    have := (Pfaffian.zeros_iff _).mpr he
    omega
  have hw : P.χ P.F.w ≠ 0 :=
    (P.split (fun _ ↦ hsum)).mpr ⟨.inl hd,hz,very_even_good_empty.mp he⟩
  obtain ⟨_,_,q,hk⟩ := ha
  obtain ⟨f,_,hf⟩ := implements q hk hw A
  exact ⟨f,hf⟩

end Central.Parameters

end BMSZ.Theory
