import CombUnipotent.Analysis.PrincipalWittFull
import CombUnipotent.Analysis.QuotientDualEndpoints

/-! # The quotient estimates with polynomial controls on the actual split axes -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory Heisenberg QuaternionicBoundary BMSZ.Analysis.Positive.Rallis
open BMSZ.Analysis.QuotientDual

theorem radial_abs (s : Form) (t : ℝ) : (matrices s).plane.radial (a s t) = |t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact (matrices s).plane.radial_a ht
  let k : K s := ⟨weyl s,weyl_unitary s⟩
  have h : k.val * a s t = a s (-t) * k.val := commute _ _
  rw [abs_of_nonpos ht,← (matrices s).plane.radial_left k,h,
    (matrices s).plane.radial_right,a,(matrices s).plane.radial_a (neg_nonneg.mpr ht)]

def geometry (s : Form) : RadialPolynomial.Geometry
    (fun g : Iso s ↦ fun _ : Fin 1 ↦ (matrices s).plane.radial g) (Fin 1) where
  exp z := a s (z 0)
  incl := LinearMap.id
  radial g := by
    funext _
    exact (matrices s).plane.radial_a ((matrices s).plane.radial_nonneg g)
  square := MvPolynomial.X 0 ^ 2
  trace z := by simp [radial_abs,sq_abs]

def doubledAxis : RadialPolynomial.Geometry embedded (Fin 1) where
  exp z := a .orthogonal (z 0)
  incl := LinearMap.pi fun _ ↦ LinearMap.proj 0
  radial g := by
    have h : orthCoord.coord (a .orthogonal (embedded g 0)) = orthCoord.coord g := by
      funext _
      exact orth.radial_a (orth.radial_nonneg g)
    exact congrArg (pad 1) h
  square := MvPolynomial.X 0 ^ 2
  trace z := by
    have h : orthCoord.coord (a .orthogonal (z 0)) = fun _ ↦ |z 0| :=
      funext fun _ ↦ radial_abs .orthogonal _
    simp [embedded,h,pad,Fin.sum_univ_succ]
    change z 0 ^ 2 = |z 0| ^ 2 + (0:ℝ)^2
    simp [sq_abs]

variable {J : Type*} [TopologicalSpace J] [CompactSpace J] {W : Oscillator (Sp × Ostar) 8}
  (D : Frames (J := J) W) (hv : Vacuum.Spherical W.vacuum)

include D hv

theorem direct_paper :
    ∃ (p q : Seminorm ℂ (CompletedTensor ℂ (Model 8))) (c : ℝ)
      (I : MatrixIntegral dh trivialCoeff (fun h ↦ W.coeff (1,h)) p q c), 0 < c ∧
      Sharp (W.move.target W.move_laws) I (geometry .symplectic)
        2 (-1) (sp.xi (dk .symplectic)) := by
  obtain ⟨p,q,c,I,hc,hI⟩ := direct D hv
  exact ⟨p,q,c,I,hc,(sharp_iff _ I _ spHC.pos).mpr hI⟩

theorem reverse_paper {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 5 Ξ) :
    ∃ (p q : Seminorm ℂ Tensor) (c : ℝ) (I : MatrixIntegral ds (source W) (source W) p q c),
      0 < c ∧ Sharp ((swap W).move.target (swap W).move_laws) I doubledAxis 2 (-3) Ξ := by
  obtain ⟨p,q,c,I,hc,hI,_⟩ := reverse_ambient D hv hΞ
  exact ⟨p,q,c,I,hc,(sharp_iff _ I _ hΞ.pos).mpr hI⟩

end BMSZ.Analysis.Principal.Model.QMat
