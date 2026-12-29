import CombUnipotent.AC.ReesReadSection

/-! # Scaled infinitesimal action becomes multiplication by a coordinate
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Filtered

variable {V X T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup T] [Module ℂ T] (F : Layers V X) (he : ∀ x, ∃ n, x ∈ F.space n)
    (b : ℤ) (j : T →ₗ[ℂ] (ℤ → X))
    (hr : j.range = ((Natural.levels F he).delay b).rees)

theorem read_coordinate (a : Coordinate V) (x y : T)
    (h : ∀ i, j y i = F.act a (j x (i-1))) :
    readSymbol F he b j hr y = MvPolynomial.X (R := ℂ) a • readSymbol F he b j hr x := by
  rw [F.X_smul]
  change F.lower.mkQ (readSection F he b j hr y) =
    F.lower.mkQ (F.shift a (readSection F he b j hr x))
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext n
  cases n with
  | zero => exact F.degree_zero _
  | succ n =>
    change j y ((↑(n+1 : ℕ) : ℤ)+b) = F.act a (j x (n+b))
    rw [h,show ((↑(n+1 : ℕ) : ℤ)+b-1) = n+b by omega]

end BMSZ.AC.Rees
