import CombUnipotent.Annihilator.VermaInterval

/-! # Finite length detected by finitely many weight spaces -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable (ν : B.Weight)

/-- All possible highest weights of nonzero subquotients are
detected inside this single finite-dimensional space. -/
def testSpace : Submodule ℂ (R.verma ν) :=
  ⨆ w : R.weyl, B.spaceAt (R.presented ν) (w.val ν-R.rho)

theorem finite_testSpace : FiniteDimensional ℂ (R.testSpace ν) := by
  have := R.finite_weyl
  have h (w : R.weyl) :
      FiniteDimensional ℂ (B.spaceAt (R.presented ν) (w.val ν - R.rho)) :=
    (R.ordinary_profile (R.presented_kernel ν) (R.presented_cyclic ν) (w.val ν)).1
  unfold testSpace
  exact Module.Finite.of_fg (Submodule.fg_iSup _ fun w ↦ Module.Finite.iff_fg.mp (h w))

theorem strict_test (ho : CentreOrbits R) :
    StrictMono (fun U : Submodule D.U (R.verma ν) ↦
      (U.restrictScalars ℂ).comap (R.testSpace ν).subtype) := by
  intro U V h
  refine lt_of_le_not_ge (fun _ hx ↦ h.le hx) ?_
  intro hc
  obtain ⟨w,x,hx,hn,hμ⟩ := R.interval_weight ν ho h
  have ht : x ∈ R.testSpace ν := by
    exact (le_iSup (fun u : R.weyl ↦ B.spaceAt (R.presented ν) (u.val ν - R.rho)) w) hμ
  exact hn (hc (show (⟨x,ht⟩ : R.testSpace ν) ∈
    (V.restrictScalars ℂ).comap (R.testSpace ν).subtype from hx))

theorem verma_length (ho : CentreOrbits R) : IsFiniteLength D.U (R.verma ν) := by
  have := R.finite_testSpace ν
  have hd := R.strict_test ν ho
  rw [isFiniteLength_iff_isNoetherian_isArtinian,isNoetherian_iff]
  exact ⟨hd.wellFoundedGT,hd.wellFoundedLT⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
