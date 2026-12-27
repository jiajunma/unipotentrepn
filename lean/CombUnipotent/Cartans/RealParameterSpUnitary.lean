import CombUnipotent.Cartans.RealParameterSpUnique

/-! # Identifying compact Cartan elements in every symplectic chart -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

def Unitary (z : Base t k A) : Prop :=
  ∀ i, z.val i * conj (z.val i) = 1

theorem compact_iff (g : H) : g.val ∈ C.compactGroup ↔ Unitary (p.torus g) := by
  constructor
  · exact compact_unit p g
  · intro hu
    refine (C.mem_compactGroup).mpr ⟨(p.subgroup g.property).1,fun x y ↦ ?_⟩
    rw [← p.P.h,← p.P.h x,p.torus_apply,p.torus_apply]
    change (B).data.B ((B).data.L _) ((B).data.J _) = (B).data.B ((B).data.L _) ((B).data.J _)
    rw [(B).data.hermitian,(B).data.hermitian]
    apply sum_congr rfl
    intro i _
    simp only [scales,map_mul]
    rw [mul_mul_mul_comm,hu i,mul_one]

omit [Fintype A] in
theorem signs_unitary (x : A → ℤˣ) : Unitary (signs t k 0 x) := by
  rintro ⟨i|(j|a),b⟩
  · exact (show (1:ℂ) * conj 1 = 1 by simp)
  · exact (show (1:ℂ) * conj 1 = 1 by simp)
  · change ((x a).val : ℂ) * conj ((x a).val : ℂ) = _
    rcases Int.units_eq_one_or (x a) with h|h <;> simp [h]

theorem signs_compact (x : A → ℤˣ) : (p.torus.symm (signs t k 0 x)).val ∈ C.compactGroup := by
  rw [compact_iff p,MulEquiv.apply_symm_apply]
  exact signs_unitary _

omit [Fintype A] in
theorem unitary_mul {z w : Base t k A} (hz : Unitary z) (hw : Unitary w) : Unitary (z*w) := by
  intro i
  change z.val i * w.val i * conj (z.val i * w.val i) = 1
  rw [map_mul,mul_mul_mul_comm,hz i,hw i,one_mul]

end BMSZ.Counting.CartanSp.Meta
