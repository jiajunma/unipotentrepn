import CombUnipotent.Cartans.RealParameterImaginaryOrder

/-! # Signed charts over a single orbit of the cross action -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB CartanB.Langlands CartanB.Langlands.Chamber
variable {W : Type} [Group W]

/-- The signed chart, the action on its right and the normalizer on its left.
The two equations for a stabilizer element express (4.5) and (4.6). -/
structure ChamberModel (S : Subgroup W) (χ : S →* ℂ) where
  t : ℕ
  s : ℕ
  r : ℕ
  A : Type
  n : ℕ
  o : Axis t s r A ≃ Fin n
  q : SignedPerm (Axis t s r A)
  right : W →* SignedPerm (Axis t s r A)
  axial : Bool
  lift : S → N t s r A
  square : ∀ x, realIncl (lift x) * q = q * right x.val
  value : ∀ x, CartanD.sign _ _ _ _ axial (lift x) = χ x

namespace ChamberModel
variable {S : Subgroup W} {χ : S →* ℂ} (M : ChamberModel S χ)

def chart (u : W) := M.q * M.right u⁻¹

def product (u : W) := orientation M.o (M.chart u) M.axial

theorem product_sq (u : W) : M.product u * M.product u = 1 := orientation_sq _ _ _

theorem returns (u : W) (k : S) : M.product (u*k.val) = χ k * M.product u := by
  have hs : χ k * χ k = 1 := by rw [← M.value]; exact CartanD.sign_sq _ _
  have hi : χ k⁻¹ = χ k := by
    apply mul_right_cancel₀ (IsUnit.ne_zero ((Group.isUnit k).map χ))
    rw [← map_mul, inv_mul_cancel, map_one, hs]
  have he : M.chart (u*k.val) = realIncl (M.lift k⁻¹) * M.chart u := by
    rw [chart,chart,mul_inv_rev,map_mul,← mul_assoc,← mul_assoc,M.square]
    rfl
  rw [product,he,orientation_move,M.value,hi]
  rfl

def compare (w u : W) := M.product (w*u) * M.product u

theorem compare_lift (w u : W) (k : S) :
    M.compare w (u*k.val) = M.compare w u := by
  rw [compare,← mul_assoc, M.returns, M.returns, mul_mul_mul_comm, ← M.value,
    CartanD.sign_sq,one_mul]
  rfl

theorem compare_mul (g h u : W) :
    M.compare (g*h) u = M.compare g (h*u) * M.compare h u := by
  rw [compare,compare,compare,mul_assoc g, mul_assoc, ← mul_assoc (M.product (h*u)),
    M.product_sq,one_mul]

end ChamberModel

def Chambers {G : Type} [Group G] (T : OrbitTable G) :=
  ∀ i : T.C, ChamberModel (T.stab i) (T.sign i)

end BMSZ.Counting.Cartans.OrbitTable
