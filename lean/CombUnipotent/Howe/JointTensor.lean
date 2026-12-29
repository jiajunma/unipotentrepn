import CombUnipotent.Howe.JointSimple

/-!
# The two tensor charts for an orthogonal and a symplectic group

The first tensor index will always be orthogonal, even when the
orthogonal group acts by postcomposition. The two scalar factors
come from the corrected forms on the two Hom spaces.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {H : ClassicalSpace E}

structure TensorChart (P : ClassicalSpace V) (Q : ClassicalSpace W) (H : ClassicalSpace E) where
  tensor : V →ₗ[ℂ] W →ₗ[ℂ] E
  scale : ℂ
  ne : scale ≠ 0
  skew : H.ε = -1
  form : ∀ x u y v, H.B (tensor x y) (tensor u v) = scale * P.B x u * Q.B y v
  dim : finrank ℂ E = finrank ℂ V * finrank ℂ W

namespace TensorChart

variable (t : TensorChart P Q H)

def RowAction (Y : End ℂ E) (X : End ℂ V) : Prop :=
  ∀ x y, Y (t.tensor x y) = t.tensor (X x) y

def ColAction (Y : End ℂ E) (X : End ℂ W) : Prop :=
  ∀ x y, Y (t.tensor x y) = t.tensor x (X y)

def direct [FiniteDimensional ℂ V] (hd : P.IsHoweDual Q) : TensorChart P Q (P.howeSpace Q hd) where
  tensor := simple P W
  scale := P.d
  ne := fun h ↦ by simpa [h] using P.d_sq
  skew := rfl
  form := pairing_simple
  dim := by rw [finrank_linearMap]

def reverse [FiniteDimensional ℂ W] (hd : Q.IsHoweDual P) : TensorChart P Q (Q.howeSpace P hd) where
  tensor := (simple Q V).flip
  scale := Q.d
  ne := fun h ↦ by simpa [h] using Q.d_sq
  skew := rfl
  form x u y v := by
    change Q.homB P (simple Q V y x) (simple Q V v u) = _
    rw [pairing_simple]
    ring
  dim := by rw [finrank_linearMap,Nat.mul_comm]

theorem direct_row [FiniteDimensional ℂ V] (hd : P.IsHoweDual Q) {X : End ℂ V} (h : X ∈ P.g) :
    (direct hd).RowAction (Fock.lie X 0) X := simple_pre h

theorem direct_col [FiniteDimensional ℂ V] (hd : P.IsHoweDual Q) (Y : End ℂ W) :
    (direct hd).ColAction (Fock.lie 0 Y) Y := simple_post Y

theorem reverse_row [FiniteDimensional ℂ W] (hd : Q.IsHoweDual P) (X : End ℂ V) :
    (reverse hd).RowAction (Fock.lie 0 X) X := fun x y ↦ simple_post X y x

theorem reverse_col [FiniteDimensional ℂ W] (hd : Q.IsHoweDual P) {Y : End ℂ W} (h : Y ∈ Q.g) :
    (reverse hd).ColAction (Fock.lie Y 0) Y := fun x y ↦ simple_pre h y x

end TensorChart

end BMSZ.Howe.JointTest
