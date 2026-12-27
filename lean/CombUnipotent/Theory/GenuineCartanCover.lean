import CombUnipotent.Theory.GeneralLinearUnitaryCover
import CombUnipotent.Theory.SplitVogan

/-! # The double cover of the split Cartan from Construction (2.6) -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

variable {n : ℕ} {x y : Param (Fin n)} {g : SignedPerm (Fin n)}

def determinant (n : ℕ) : Param (Fin n) := ⟨fun _ ↦ true,fun _ ↦ 0⟩

def orientation (n : ℕ) : Character n := SplitVogan.character (determinant n)

theorem product (a : Torus n) : orientation n a = ∏ i, GLPrincipal.sgn (a i).val := by
  simp [orientation,determinant,SplitVogan.character,GLPrincipal.term,Param.ν]

theorem orientation_diagonal (a : Torus n) :
    orientation n a = GLUnitary.signDet (Fin n) (Matrix.GeneralLinearGroup.diagonal a) := by
  rw [product,GLUnitary.signDet_apply,← GLPrincipal.sgn_eq
    (Matrix.GeneralLinearGroup.det_ne_zero _)]
  change _ = GLPrincipal.sgn (Matrix.diagonal fun i ↦ (a i).val).det
  rw [Matrix.det_diagonal]
  simp only [GLPrincipal.sgn,← Complex.ofReal_prod,← Finset.prod_div_distrib,Finset.abs_prod]

theorem invariant (g : SignedPerm (Fin n)) (a : Torus n) :
    orientation n (pull g a) = orientation n a := by
  have h : Carries g (determinant n) (determinant n) := by
    intro i
    simp [determinant]
  exact (DFunLike.congr_fun (SplitVogan.action h) a).symm

/-- Pull back the already constructed double cover along the diagonal. -/
def group (n : ℕ) : Subgroup (Torus n × ℂˣ) :=
  (GLUnitary.cover (Fin n)).comap
    (Matrix.GeneralLinearGroup.diagonal.prodMap (MonoidHom.id _))

theorem mem (a : Torus n) (z : ℂˣ) :
    (a,z) ∈ group n ↔ (z : ℂ)^2 = orientation n a := by
  rw [orientation_diagonal]
  exact GLUnitary.mem_cover _

def torus (n : ℕ) : group n →* Torus n := (MonoidHom.fst _ _).comp (group n).subtype

def phase (n : ℕ) : group n →* ℂ :=
  (Units.coeHom ℂ).comp ((MonoidHom.snd _ _).comp (group n).subtype)

theorem square (t : group n) : phase n t ^ 2 = orientation n (torus n t) :=
  (mem _ _).mp t.property

theorem onto (n : ℕ) : Function.Surjective (torus n) := by
  intro a
  obtain ⟨g,hg⟩ := GLUnitary.projection_onto (Fin n) (Matrix.GeneralLinearGroup.diagonal a)
  refine ⟨⟨(a,g.val.2),(mem _ _).mpr ?_⟩,rfl⟩
  rw [orientation_diagonal,← hg]
  exact GLUnitary.chi_square _

def deck (n : ℕ) : group n := ⟨(1,-1),(mem _ _).mpr (by simp)⟩

theorem ext {a b : group n} (ht : torus n a = torus n b) (hz : phase n a = phase n b) : a = b :=
  Subtype.ext (Prod.ext ht (Units.ext hz))

end BMSZ.Theory.GenuineCartan
