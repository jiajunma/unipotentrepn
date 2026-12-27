import CombUnipotent.Theory.CentralPoint
import CombUnipotent.Cartans.RealMatrixDetActive
import CombUnipotent.Cartans.RealMatrixDetReflection

/-! # Determinants on the actual covering group -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen
open Analysis.Polar.Lie

namespace Central

/-- Determinant on the real matrix quotient of the acting group. -/
def det (S : Stage) (g : S.G) : ℂ :=
  LinearMap.det (S.matrix.rep (S.native.cover.proj g)).val.toLinearMap

variable {S : Stage}

theorem det_star (hk : S.sig.kind = .Dstar) (g : S.G) : det S g = 1 := by
  apply S.space.real_det_one
  rw [S.native.matched.d]
  simp [grading,hk]

theorem det_orthogonal (hk : S.sig.kind = .D) (hn : S.rows ≠ []) :
    ∃ g : S.G, det S g = -1 := by
  have hd : 0 < Module.finrank ℂ S.V := by
    have hm : 0 < S.rows.sum := by
      obtain ⟨x,xs,e⟩ := List.exists_cons_of_ne_nil hn
      have hp := S.positive x (by simp [e])
      rw [e,List.sum_cons]
      omega
    have hr := S.dimension
    rw [hk,show Kind.D.shift = 0 from rfl, add_zero] at hr
    have hh : S.sig.dim = S.rows.sum := by exact_mod_cast hr
    rw [← S.space.gradingSignature_sum,S.native.matched.signature]
    change 0 < S.sig.dim
    rwa [hh]
  obtain ⟨d,_,_,he⟩ := S.space.real_reflection
    (by rw [S.native.matched.eps]; simp [sign,Analysis.Polar.Lie.diagonal,hk])
    (by rw [S.native.matched.d]; simp [grading,hk]) hd
  obtain ⟨u,hu⟩ := S.matrix.rep.surjective d
  obtain ⟨g,hg⟩ := S.native.cover.onto u
  exact ⟨g,by rw [det,hg,hu,he]⟩

end Central

end BMSZ.Theory
