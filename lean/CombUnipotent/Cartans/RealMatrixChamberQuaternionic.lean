import CombUnipotent.Cartans.RealMatrixChamberReal

/-! # The imaginary signs under the quaternionic pair conversion -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.ChamberModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard CartanQ CartanQ.Langlands
variable {t s r n : ℕ} {A B G T K L W : Type} [Group W] [Group L]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  [Fintype T] {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

def quat (x : Marked C M e o) (h : x.read = 1) (ρ : W →* CartanSp.Cross B G)
    (χ : L →* ℂ) (hχ : ∀ z, χ z * χ z = 1)
    (lift : H (Fin t) × L → CartanB.Langlands.N t s r (Fin 0))
    (hl : ∀ g, CartanB.realIncl (lift g) = M.W.incl g)
    (hs : ∀ g, CartanD.sign _ _ _ _ M.axial (lift g) = imaginary _ χ g) :
    ChamberModel (x.entry h ρ χ hχ).stab (x.entry h ρ χ hχ).sign where
  t := t
  s := s
  r := r
  A := Fin 0
  n := n
  o := o
  q := Langlands.chart M.a M.b 1
  right := (Wreath.block (M.source e)).comp ρ
  axial := M.axial
  lift w := lift (move M.a (x.returning h ρ w))
  square w := by
    rw [hl]
    apply Eq.symm
    apply (M.transport e 1 1 _ _).mpr
    rw [one_mul,mul_one]
    exact x.returning_eq h ρ w
  value w := (hs _).trans (move_sign M.a χ (x.returning h ρ w))

def liftC (g : Q.QC t s r) : CartanB.Langlands.N t s r (Fin 0) :=
  (((g.1,1),g.2.1),g.2.2)

theorem liftC_map (g : Q.QC t s r) : CartanB.realIncl (liftC g) = Q.realizeC g :=
  (Q.c_map g).symm

theorem liftC_sign (g : Q.QC t s r) :
    CartanD.sign _ _ _ _ true (liftC g) = imaginary _ (CartanQ.signC s r) g := rfl

def liftD (g : Q.QD t s) : CartanB.Langlands.N t s 0 (Fin 0) :=
  CartanSp.expand ((g.1,1),g.2)

theorem liftD_map (g : Q.QD t s) : CartanB.realIncl (liftD g) = Q.realizeD g :=
  (Q.d_map g).symm

theorem liftD_sign (g : Q.QD t s) :
    CartanD.sign _ _ _ _ false (liftD g) = imaginary _ (Wreath.ordinary true) g := by
  change eta g.1 * (Wreath.factor true false (permute g.2) *
    Wreath.factor true false (n := 0) 1) = eta g.1 * Wreath.ordinary true g.2
  rw [map_one,mul_one]
  change eta g.1 * (Wreath.ordinary true g.2 * 1) = _
  rw [mul_one]

end BMSZ.Counting.Cartans.OrbitTable.ChamberModel
