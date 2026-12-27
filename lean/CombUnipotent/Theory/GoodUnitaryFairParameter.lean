import CombUnipotent.Theory.GoodUnitaryFairWeights

/-! # The infinitesimal character before and after the genuine twist -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open UnitaryLift

def translate (a : ℤ) : Multiset ℤ →+ Multiset ℤ where
  toFun s := s.map (fun z ↦ z + a)
  map_zero' := rfl
  map_add' _ _ := Multiset.map_add _ _ _

theorem translate_inverse (a : ℤ) (s : Multiset ℤ) :
    translate a (translate (-a) s) = s := by
  change (s.map _).map _ = s
  simp [Multiset.map_map]

theorem parameter_sum (xs : DualPart) : parameter xs = (xs.map row).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [parameter,List.map_cons,List.sum_cons,ih]

namespace Blocks

variable {pq : Signs} (B : Blocks pq)

theorem strings : ∑ i, row (B.d i) = parameter B.lengths := by
  rw [parameter_sum,B.lengths_eq,List.map_ofFn,Fin.sum_ofFn]
  rfl

/-- Twice the infinitesimal character, in the normalization in which
the inducing line contributes its differential plus rho(u). -/
def infinitesimal (l : B.Index → ℤ) : Multiset ℤ :=
  ∑ i, translate (B.shifted l i) (row (B.d i))

theorem ordinary_parameter {cv : Bool} (h : TypeA.Good cv B.lengths) :
    B.infinitesimal (B.weight cv) = translate (-cv.toNat) (parameter B.lengths) := by
  rw [← B.strings,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [B.shifted_weight h]

theorem genuine_parameter {cv : Bool} (h : TypeA.Good cv B.lengths) :
    translate cv.toNat (B.infinitesimal (B.weight cv)) = parameter B.lengths := by
  rw [B.ordinary_parameter h,translate_inverse]

end Blocks

theorem pup_parameter (t : PUP) :
    translate t.cover.toNat ((ofPUP t).infinitesimal ((ofPUP t).weight t.cover)) =
      parameter t.shape.colLens := by
  rw [(ofPUP t).genuine_parameter (pup_good t),pup_lengths]

end BMSZ.Theory.GoodUnitary.Fair
