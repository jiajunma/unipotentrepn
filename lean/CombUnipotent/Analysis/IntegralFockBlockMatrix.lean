import CombUnipotent.Analysis.IntegralFockBlockLift

/-! # The actual diagonal map into the ambient matrix group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup} (d : OrthogonalSum R.space A.space U.space)

def matrix : A.G × U.G →* R.H :=
  R.matrix.rep.symm.toMonoidHom.comp
    { toFun := fun x ↦
        let g := A.native.defining.data.rep x.1
        let y := U.native.defining.data.rep x.2
        let e := (d.e.trans (g.val.prodCongr y.val)).trans d.e.symm
        have he (z) : d.e (e z) = (g.val (d.e z).1,y.val (d.e z).2) :=
          d.e.apply_symm_apply _
        ⟨e,by
          constructor
          · intro z w
            rw [d.form,d.form,he,he]
            exact congrArg₂ (· + ·) (congrArg Neg.neg (g.property.1 _ _)) (y.property.1 _ _)
          intro z
          apply d.e.injective
          rw [d.real,he,he,d.real]
          exact Prod.ext (g.property.2 _) (y.property.2 _)⟩
      map_one' := by
        apply Subtype.ext
        apply LinearEquiv.ext
        intro z
        change d.e.symm ((A.native.defining.data.rep 1).val (d.e z).1,
          (U.native.defining.data.rep 1).val (d.e z).2) = z
        rw [map_one,map_one]
        exact d.e.symm_apply_apply _
      map_mul' := by
        intro x y
        apply Subtype.ext
        apply LinearEquiv.ext
        intro z
        let g := A.native.defining.data.rep
        let h := U.native.defining.data.rep
        change d.e.symm ((g (x.1 * y.1)).val (d.e z).1,(h (x.2 * y.2)).val (d.e z).2) =
          d.e.symm ((g x.1).val (d.e (d.e.symm ((g y.1).val (d.e z).1,
            (h y.2).val (d.e z).2))).1,(h x.2).val (d.e (d.e.symm ((g y.1).val (d.e z).1,
            (h y.2).val (d.e z).2))).2)
        rw [map_mul,map_mul,d.e.apply_symm_apply]
        rfl }

theorem matrix_eq (g : A.G) (y : U.G) :
    d.Diagonal (R.matrix.rep (matrix d (g,y)))
      (A.native.defining.data.rep g) (U.native.defining.data.rep y) := by
  intro x
  unfold matrix
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact d.e.apply_symm_apply _

theorem matrix_compact (g : A.native.K) (y : U.native.K) :
    matrix d (g.val,y.val) ∈ R.matrix.compact := by
  rw [R.matrix.mem_compact]
  exact diagonal_compact d (matrix_eq d _ _) g.property y.property

theorem matrix_ker {g : A.G} {y : U.G} (h : matrix d (g,y) = 1) :
    A.native.defining.data.rep g = 1 ∧ U.native.defining.data.rep y = 1 := by
  have e (v : A.V) (w : U.V) :
      (v,w) = ((A.native.defining.data.rep g).val v,(U.native.defining.data.rep y).val w) := by
    have p := matrix_eq d g y (d.e.symm (v,w))
    rw [h,map_one,show (1 : R.space.realGroup).val = LinearEquiv.refl ℂ R.V from rfl,
      LinearEquiv.refl_apply,d.e.apply_symm_apply] at p
    exact p
  exact ⟨Subtype.ext (LinearEquiv.ext fun v ↦ congrArg Prod.fst (e v 0).symm),
    Subtype.ext (LinearEquiv.ext fun w ↦ congrArg Prod.snd (e 0 w).symm)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
