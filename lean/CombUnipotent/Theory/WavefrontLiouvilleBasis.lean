import CombUnipotent.Theory.WavefrontLiouvilleBlocks
import CombUnipotent.Theory.WavefrontKirillovBlocks

/-! # The ordered induction basis and the absolute Kirillov determinant -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)
  {ι κ : Type}

def TangentRegular.basis (d : Basis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) :
    Basis (ι ⊕ κ ⊕ ι) ℝ (orbitTangent C X) :=
  (d.prod (b.prod d)).map h.iso

theorem TangentRegular.basis_vertical (d : Basis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) (i : ι) :
    h.basis d b (.inl i) = h.iso (d i,0,0) := by
  rw [TangentRegular.basis,Basis.map_apply,Basis.prod_apply]
  rfl

theorem TangentRegular.basis_middle (d : Basis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) (i : κ) :
    h.basis d b (.inr (.inl i)) = h.iso (0,b i,0) := by
  rw [TangentRegular.basis,Basis.map_apply,Basis.prod_apply]
  change h.iso (0,(b.prod d) (.inl i)) = _
  rw [Basis.prod_apply]
  rfl

theorem TangentRegular.basis_horizontal (d : Basis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) (i : ι) :
    h.basis d b (.inr (.inr i)) = h.iso (0,0,d i) := by
  rw [TangentRegular.basis,Basis.map_apply,Basis.prod_apply]
  change h.iso (0,(b.prod d) (.inr i)) = _
  rw [Basis.prod_apply]
  rfl

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem TangentRegular.determinant (d : Basis ι ℝ (realRadical C P))
    (b : Basis κ ℝ (orbitTangent hp.adapted.space N)) :
    |(LinearMap.BilinForm.toMatrix (h.basis d b) (kirillov C X)).det| =
      |(LinearMap.BilinForm.toMatrix b (kirillov hp.adapted.space N)).det| *
      |(LinearMap.BilinForm.toMatrix d (radicalPhase C P)).det| ^ 2 := by
  apply det_paired
  · intro i j
    rw [BilinForm.toMatrix_apply,BilinForm.toMatrix_apply]
    exact kirillov_skew _ _
  · intro i j
    rw [BilinForm.toMatrix_apply,h.basis_vertical,h.basis_vertical,h.vertical_vertical]
  · intro i j
    rw [BilinForm.toMatrix_apply,h.basis_middle,h.basis_vertical,h.middle_vertical]
  · intro i j
    rw [BilinForm.toMatrix_apply,BilinForm.toMatrix_apply,
      h.basis_horizontal,h.basis_vertical,h.horizontal_vertical]
  · intro i j
    rw [BilinForm.toMatrix_apply,BilinForm.toMatrix_apply,
      h.basis_middle,h.basis_middle,h.middle_middle]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
