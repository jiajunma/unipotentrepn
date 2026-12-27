import CombUnipotent.Cartans.RealMatrixBMarkedPacket
import CombUnipotent.Cartans.RealMatrixMarkedPacket
import CombUnipotent.Cartans.RealMatrixSpMarkedPacket
import CombUnipotent.Cartans.RealFrameQClasses

/-! # The real form in the given packet determines the original matrix model -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

/-- The same model of the given signature as for the signed orbit calculation. -/
abbrev space := (RowModel.model P.s P.z).space

theorem space_signature : P.space.gradingSignature = P.z :=
  RowModel.signature P.form.allowed

theorem space_type : RowType P.space P.s 0 := RowModel.type _ _

theorem space_dot : P.space.d = if oddFree P.s then 1 else -1 := by
  simpa only [pow_zero,mul_one] using P.space_type.dot

theorem space_sign : P.space.ε = if orthogonal P.s then 1 else -1 :=
  P.space_type.sign

theorem space_J : P.space.ε * P.space.d = if quaternionic P.s then -1 else 1 :=
  P.space_type.square

theorem oddData (h : P.s = .B) : TypeBModel.Input P.space P.z.1 P.z.2 :=
  P.odd_input h (by rw [P.space_sign,h]; rfl) (by rw [P.space_dot,h]; rfl) P.space_signature

def evenData (h : P.s = .D) : TypeDModel.Input P.space P.z.1 P.z.2 P.xs :=
  Classical.choice (P.oriented_input h (by rw [P.space_sign,h]; rfl)
    (by rw [P.space_dot,h]; rfl) P.space_signature)

theorem symplecticData (h : P.s = .C ∨ P.s = .M) :
    TypeSpModel.Input P.space (TypeSpModel.rank P.xs P.s) :=
  P.symplectic_input h
    (by rcases h with h|h <;> rw [P.space_sign,h] <;> rfl)
    (by rcases h with h|h <;> rw [P.space_dot,h] <;> rfl) P.space_signature

theorem quaternionicData (h : P.s = .Cstar ∨ P.s = .Dstar) :
    CartanQ.Langlands.Input P.space P.s P.z where
  kind := h
  he := by rw [P.space_sign]; rcases h with h|h <;> rw [h] <;> rfl
  hj := by rw [P.space_J]; rcases h with h|h <;> rw [h] <;> rfl
  hs := P.space_signature

end BMSZ.Theory.Packet
