import CombUnipotent.Theory.SiegelEmptyRallis

/-! # A two-dimensional alternating form transforms by determinant -/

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

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem transforms (B : LinearMap.BilinForm ℂ V) (hb : B.IsAlt)
    (hd : finrank ℂ V = 2) (f : End ℂ V) (x y : V) :
    B (f x) (f y) = LinearMap.det f * B x y := by
  let b := Module.finBasisOfFinrankEq ℂ V hd
  have ev (i : Fin 2) : f (b i) =
      (b.repr (f (b i))) 0 • b 0 + (b.repr (f (b i))) 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr (f (b i))).symm
  have h : B.comp f f = LinearMap.det f • B := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    rw [LinearMap.BilinForm.comp_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
      ← LinearMap.det_toMatrix b,Matrix.det_fin_two]
    rw [ev i,ev j]
    simp only [LinearMap.toMatrix_apply,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,hb (b 0),hb (b 1)]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,hb (b 0),hb (b 1),← LinearMap.IsAlt.neg hb (b 0) (b 1)] <;>
      ring
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

end BMSZ.Theory.SiegelFourier
