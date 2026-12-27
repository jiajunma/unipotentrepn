import CombUnipotent.Cayley.TransportHom

/-! # The real form of each Hom space and the two orbit signatures -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}
open BMSZ.Orbit.OrthogonalFamily

namespace Model
variable (P : Model t l)

def rowSpace (i : Fin l) : ClassicalSpace (Mult t i.val) :=
  (P.A.M i).space.rebase (P.identify i).symm

theorem rowIso (i : Fin l) : CartanIso (P.A.M i).space (P.rowSpace i) (P.identify i) := by
  refine ⟨(rebase_preserves _ _).symm,fun x ↦ ?_⟩
  change P.identify i ((P.A.M i).space.L ((P.identify i).symm (P.identify i x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem rowType {s : Analysis.Kind} (hs : RowType C s 0) (i : Fin l) :
    RowType (P.rowSpace i) s i.val := by
  constructor
  · change (P.A.M i).space.d * (-1)^i.val = _
    rw [← P.A.d,mul_assoc,signs,mul_one,hs.eq_dot]
  · change (P.A.M i).space.ε * (P.A.M i).space.d = _
    rw [← P.A.square]
    exact hs.square

theorem raised : Conjugate (Blocks.total P.A).space C (Blocks.triple P.A).E t.E P.e := by
  refine ⟨P.iso.toPreserves,?_⟩
  simpa only [map_E] using! P.intertwines Sl.E

variable [FiniteDimensional ℂ V]

theorem rows : t.e.read l = List.ofFn (fun i ↦ (P.rowSpace i).gradingSignature) := by
  rw [← P.raised.read (Blocks.triple P.A).e t.e,Blocks.read,StringFamily.read]
  exact congrArg List.ofFn (funext fun i ↦ (P.rowIso i).toPreserves.signature)

theorem row_signature (i : Fin l) : (P.rowSpace i).gradingSignature = t.e.pair i.val := by
  have hk := P.raised.nilpotent (show (Blocks.triple P.A).E ^ l = 0 from P.A.nilpotent)
  rw [← t.e.read_value hk,P.rows]
  simp [SYD.value,List.getD,i.isLt]

theorem row_graded {s : Analysis.Kind} (hs : RowType C s 0) (i : Fin l) :
    (P.rowSpace i).gradingSignature = Moment.Signed.pair C t.X i.val :=
  (P.row_signature i).trans (t.multiplicities hs i.val).symm

end Model

end St

end BMSZ.Cayley
