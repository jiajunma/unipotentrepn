import CombUnipotent.Theory.SiegelFourierForm

/-! # The compact Siegel stabilizer is exactly the determinant kernel -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open SiegelSeed
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (D : Frame C) (he : C.ε = 1) (hL : C.d = -1)

include hL

theorem minus_ext {x : V} (hx : C.L x = -I • x) (h : ∀ y : Fock.P C, C.B x y = 0) :
    x = 0 := by
  have hJ : C.J x ∈ Fock.P C := by
    rw [Fock.positive_grade hL,End.mem_eigenspace_iff,← C.comm,hx,map_smulₛₗ,
      map_neg,Complex.conj_I,neg_neg]
  by_contra hn
  have hp := C.h_pos hn
  rw [ClassicalSpace.h,hx,LinearMap.BilinForm.smul_left,h ⟨_,hJ⟩,mul_zero,Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

variable {g : C.realGroup} (hk : g.val ∈ C.compactGroup)

theorem commutes (hg : ∀ u v, form D (Fock.posK g hk u) (Fock.posK g hk v) = form D u v)
    (x : Fock.P C) : D.proj (g.val x) = g.val (D.proj x) := by
  apply sub_eq_zero.mp
  apply minus_ext hL
  · rw [map_sub,show C.L (D.proj (g.val x)) = _ from L_proj D hL (Fock.posK g hk x),
      hk.2,L_proj D hL,map_sub,map_smul,map_smul]
    change I • g.val x - I • D.proj (g.val x) - (I • g.val x - I • g.val (D.proj x)) = _
    rw [neg_smul,smul_sub]
    abel
  · intro y
    let z := Fock.posK g⁻¹ (C.compactGroup.inv_mem hk) y
    have hz : g.val z = y := g.val.apply_symm_apply y.val
    change C.B _ y.val = 0
    rw [← hz,map_sub,LinearMap.sub_apply,g.prop.1,sub_eq_zero]
    exact hg x z

variable [FiniteDimensional ℂ V] (hd : finrank ℂ (Fock.P C) = 2)

include he hd in
theorem stabilizer : Keeps D.X g ↔ LinearMap.det (Fock.posK g hk) = 1 := by
  have h := transforms (form D) (alternating D he hL) hd (Fock.posK g hk)
  constructor
  · intro hg
    have ht : 0 < finrank ℂ D.X := by rw [D.grade.finrank_eq,hd]; decide
    have := finrank_pos_iff.mp ht
    obtain ⟨x,hx⟩ := exists_ne (0 : D.X)
    let u := D.plus x
    let v := D.plus (D.J x)
    have hv : form D (Fock.posK g hk u) (Fock.posK g hk v) = form D u v := by
      change C.B (D.proj (g.val u)) (g.val v) = _
      rw [D.commute (D.compact_levi hg hk),g.prop.1]
      rfl
    apply mul_right_cancel₀ (form_witness D hL hx)
    exact ((h u v).symm.trans hv).trans (one_mul _).symm
  · intro hg
    have ht := commutes D hL hk (fun u v ↦ by rw [h,hg,one_mul])
    intro x hx
    let q : D.X := ⟨x,hx⟩
    have he' := ht (D.plus q)
    rw [D.plus_proj] at he'
    exact he' ▸ D.proj_mem _

end BMSZ.Theory.SiegelFourier
