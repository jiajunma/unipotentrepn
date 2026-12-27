import CombUnipotent.Theory.FineMatrixLevi

/-! # Closedness of the flag stabilizer and continuity of the restriction -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
namespace Model
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)

/-- Continuous ambient coordinates for the Levi restriction. -/
def realBlock (g : G) : Matrix (Slots b) (Slots b) ℝ :=
  .of fun i j ↦ (D.matrix F g (e.symm i) (e.symm j)).re

theorem realBlock_eq (g : D.parabolic F e) :
    D.realBlock F e g = (D.levi F e g).val.val := by
  ext i j
  simp [realBlock,D.matrix_eq F e (D.levi_restricts F e g),toCoord]

/-- Equations for the restriction to be real and to stabilize the ordered flag. -/
def Flag (g : G) : Prop :=
  (∀ x, (D.act g).val (F.inl x) = F.inl (toCoord e (D.realBlock F e g) *ᵥ x)) ∧
    (D.realBlock F e g).BlockTriangular Sigma.fst

theorem flag_of_mem {g : G} (h : g ∈ D.parabolic F e) : D.Flag F e g := by
  let p : D.parabolic F e := ⟨g,h⟩
  change D.Flag F e p
  rw [Flag,D.realBlock_eq]
  exact ⟨D.levi_restricts F e p,(D.levi F e p).property⟩

theorem realBlock_product {g h : G} (hg : D.Flag F e g) (hh : D.Flag F e h) (he : g*h = 1) :
    D.realBlock F e g * D.realBlock F e h = 1 := by
  apply toCoord_injective e
  rw [map_mul,map_one]
  apply Matrix.mulVec_injective
  funext x
  have hh' : (D.act g).val ((D.act h).val (F.inl x)) = F.inl x := by
    change (D.act g * D.act h).val (F.inl x) = _
    rw [← map_mul,he,map_one]
    rfl
  rw [hh.1,hg.1,Matrix.mulVec_mulVec] at hh'
  rw [Matrix.one_mulVec]
  simpa only [F.section_] using congrArg F.read hh'

theorem mem_iff (g : G) :
    g ∈ D.parabolic F e ↔ D.Flag F e g ∧ D.Flag F e g⁻¹ := by
  constructor
  · intro h
    exact ⟨D.flag_of_mem F e h,D.flag_of_mem F e ((D.parabolic F e).inv_mem h)⟩
  · rintro ⟨h,hi⟩
    exact ⟨⟨⟨D.realBlock F e g,D.realBlock F e g⁻¹,
      D.realBlock_product F e h hi (mul_inv_cancel g),
      D.realBlock_product F e hi h (inv_mul_cancel g)⟩,h.2⟩,h.1⟩

variable [TopologicalSpace G]

theorem realBlock_continuous (hc : D.Coefficients) : Continuous (D.realBlock F e) :=
  continuous_matrix fun i j ↦
    Complex.continuous_re.comp ((D.matrix_continuous F hc).matrix_elem (e.symm i) (e.symm j))

theorem flag_closed (hc : D.Coefficients) : IsClosed {g | D.Flag F e g} := by
  have hr := D.realBlock_continuous F e hc
  have ht : Continuous (fun g ↦ toCoord e (D.realBlock F e g)) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (hr.matrix_elem (e i) (e j))
  unfold Flag
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    have hd (v w : V) : v = w ↔ ∀ f : Module.Dual ℂ V, f v = f w := by
      rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
      simp only [map_sub,sub_eq_zero]
    simp_rw [hd]
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro f
    exact isClosed_eq (hc (F.inl x) f)
      ((f.comp F.inl).continuous_of_finiteDimensional.comp
        (ht.matrix_mulVec (continuous_const (y := x))))
  · unfold Matrix.BlockTriangular
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hr.matrix_elem i j) continuous_const

variable [IsTopologicalGroup G]

theorem parabolic_closed (hc : D.Coefficients) : IsClosed (D.parabolic F e : Set G) := by
  have he : (D.parabolic F e : Set G) = {g | D.Flag F e g} ∩ (Inv.inv ⁻¹' {g | D.Flag F e g}) :=
    Set.ext fun g ↦ D.mem_iff F e g
  rw [he]
  exact (D.flag_closed F e hc).inter ((D.flag_closed F e hc).preimage continuous_inv)

theorem levi_continuous (hc : D.Coefficients) : Continuous (D.levi F e) := by
  have hv : Continuous (fun g : D.parabolic F e ↦ (D.levi F e g).val.val) := by
    simp_rw [← D.realBlock_eq F e]
    exact (D.realBlock_continuous F e hc).comp continuous_subtypeVal
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨hv,?_⟩
  have hh := hv.comp (continuous_inv (G := D.parabolic F e))
  simp only [Function.comp_def,map_inv] at hh
  exact hh

end Model

end BMSZ.Theory.FineMatrix
