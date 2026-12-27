import CombUnipotent.Analysis.SymplecticSumDeterminant

/-! # Identification of the graded determinant and its restriction to blocks -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}


namespace OrthogonalSum
open LinearMap

variable (P)

/-- The actual determinant on the positive eigenspace. -/
def grade (g : P.realGroup) (hg : g.val ∈ P.compactGroup) :
    Module.End ℂ (Module.End.eigenspace P.S 1) :=
  g.val.toLinearMap.restrict (by
    intro x hx
    rw [Module.End.mem_eigenspace_iff,one_smul] at hx ⊢
    exact (S_comm P g hg x).trans (congrArg g.val hx))

def grades : X ≃ₗ[ℂ] Module.End.eigenspace P.S 1 × Module.End.eigenspace P.S (-1) where
  toFun x :=
    (⟨plus P x,by rw [Module.End.mem_eigenspace_iff,S_plus,one_smul]⟩,
     ⟨minus P x,by rw [Module.End.mem_eigenspace_iff,S_minus,neg_one_smul]⟩)
  invFun y := y.1.val + y.2.val
  left_inv := plus_add_minus P
  right_inv y := by
    have hx := (Module.End.mem_eigenspace_iff.mp y.1.property)
    have hy := (Module.End.mem_eigenspace_iff.mp y.2.property)
    rw [one_smul] at hx
    rw [neg_one_smul] at hy
    apply Prod.ext
    · apply Subtype.ext
      change plus P (_ + _) = _
      rw [map_add,plus_fixed P hx,plus_kills P hy,add_zero]
    · apply Subtype.ext
      change minus P (_ + _) = _
      rw [map_add,minus_kills P hx,minus_fixed P hy,zero_add]
  map_add' x y := Prod.ext (Subtype.ext (map_add _ x y)) (Subtype.ext (map_add _ x y))
  map_smul' a x := Prod.ext (Subtype.ext (map_smul _ a x)) (Subtype.ext (map_smul _ a x))

theorem det_grade [FiniteDimensional ℂ X] (g : P.realGroup) (hg : g.val ∈ P.compactGroup) :
    LinearMap.det (positive P g) = LinearMap.det (grade P g hg) := by
  let e := grades P
  have he : positive P g = e.symm.toLinearMap.comp
      (((grade P g hg).prodMap LinearMap.id).comp e.toLinearMap) := rfl
  rw [he]
  refine (LinearMap.det_conj ((grade P g hg).prodMap LinearMap.id) e.symm).trans ?_
  rw [LinearMap.det_prodMap,det_id,mul_one]

theorem det_ne [FiniteDimensional ℂ X] (hd : P.d = -1) (g : P.realGroup)
    (hg : g.val ∈ P.compactGroup) : LinearMap.det (positive P g) ≠ 0 :=
  left_ne_zero_of_mul (by rw [complementary_det P hd g hg]; exact one_ne_zero)

variable (d : OrthogonalSum D Q R)
  {a : D.realGroup} {b : Q.realGroup} {c : R.realGroup}

theorem diagonal_compact (ha : d.Diagonal a b c)
    (hb : b.val ∈ Q.compactGroup) (hc : c.val ∈ R.compactGroup) : a.val ∈ D.compactGroup := by
  refine ⟨a.property,fun x ↦ d.e.injective ?_⟩
  rw [d.quarter,ha,ha,d.quarter]
  simp only [map_neg]
  exact congrArg₂ Prod.mk (congrArg Neg.neg (hb.2 _)) (hc.2 _)

theorem block_S (hQ : D.d = Q.d) (hR : D.d = R.d) (x : W) :
    d.e (D.S x) = (-Q.S (d.e x).1,R.S (d.e x).2) := by
  rw [D.S_apply,map_smul,d.quarter,Q.S_apply,R.S_apply,Prod.smul_mk,smul_neg,← hQ,← hR]

theorem block_plus (hQ : D.d = Q.d) (hR : D.d = R.d) (x : W) :
    d.e (plus D x) = (minus Q (d.e x).1,plus R (d.e x).2) := by
  simp only [plus_apply,minus_apply,map_smul,map_add,d.block_S hQ hR,Prod.ext_iff,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,sub_eq_add_neg,and_self]

theorem block_minus (hQ : D.d = Q.d) (hR : D.d = R.d) (x : W) :
    d.e (minus D x) = (plus Q (d.e x).1,minus R (d.e x).2) := by
  simp only [plus_apply,minus_apply,map_smul,map_sub,d.block_S hQ hR,Prod.ext_iff,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,sub_neg_eq_add,and_self]

theorem block_det [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
    (hQ : D.d = Q.d) (hR : D.d = R.d) (ha : d.Diagonal a b c) :
    LinearMap.det (positive D a) =
      LinearMap.det (negative Q b) * LinearMap.det (positive R c) := by
  rw [← LinearMap.det_prodMap,← LinearMap.det_conj _ d.e]
  congr 1
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := d.e.surjective v
  unfold Diagonal at ha
  simp only [comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,pos_apply,map_add,ha,
    d.block_plus hQ hR,d.block_minus hQ hR,prodMap_apply,OrthogonalSum.neg_apply,Prod.mk_add_mk]
  rw [add_comm (b.val _)]


end OrthogonalSum
end BMSZ.Analysis.Symplectic
