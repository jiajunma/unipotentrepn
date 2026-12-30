import CombUnipotent.AC.HomPoints

/-! # Normal ordering on a signed site -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000

/-- Apply the two signed letters in their prescribed order. -/
theorem signed_product {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
    {H : ClassicalSpace E} (b : Darboux H ι) (σ : ι → Bool) (i j : ι) (p : Pol ι) :
  letters (polarize b σ) (b.e i) (letters (polarize b σ) (b.f j) p) =
        (if σ i then X i * (if σ j then pderiv j p else X j * p)
         else -pderiv i (if σ j then pderiv j p else X j * p)) := by
  rw [(signed_letters b σ i _).1, (signed_letters b σ j p).2]

/-- The vacuum acquires a scalar precisely at a repeated unequal-sign site. -/
theorem site_one {ι : Type} [Fintype ι] (σ : ι → Bool) (i j : ι) [DecidableEq ι] :
  (if σ i then X i * (if σ j then pderiv j (1 : Pol ι) else X j * 1)
         else -pderiv i (if σ j then pderiv j (1 : Pol ι) else X j * 1)) =
        quadraticSite σ i j - (if i = j ∧ σ i = false then 1 else 0) := by
  classical
  by_cases hij : i = j
  · subst i
    cases hσ : σ j <;>
      simp [quadraticSite, hσ, pderiv_X, pderiv_one, Pi.single_apply]
  · have hji : j ≠ i := Ne.symm hij
    cases hsi : σ i <;> cases hσj : σ j <;>
      simp [quadraticSite, hsi, hσj, hij, hji, pderiv_X, pderiv_one, Pi.single_apply]

end BMSZ.AC.TypeA.HomSymbol
