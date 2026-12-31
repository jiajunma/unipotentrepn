import CombUnipotent.LeviExtension.PencilShortBasis
import CombUnipotent.LeviExtension.PencilShortNormalized
import CombUnipotent.Analysis.IntegralMarkWitness

/-! # Normalize the two eigenvectors and form their sum and difference -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {a : ℂ}

/-- Normalize the two eigenvectors and form their sum and difference. -/
theorem pencil_short_split (he : Q.ε = 1) (hd : Q.d = 1) (ht : T ∈ Q.p)
    (hp : 0 < finrank ℂ (Q.kernelEndPiece T 0 1))
    (hn : 0 < finrank ℂ (Q.kernelEndPiece T 0 (-1))) :
    ∃ u v : V, T u = 0 ∧ T v = 0 ∧ Q.S u = v ∧ Q.B u u = 0 ∧ Q.B v v = 0 ∧ Q.B u v = 1 := by
  obtain ⟨x, htx, hsx, hbx⟩ := pencil_short_basis (a := 1) he hd ht (by norm_num) hp (1 / 2)
  obtain ⟨y, hty, hsy, hby⟩ := pencil_short_basis (a := -1) he hd ht (by norm_num) hn (-(1 / 2))
  rw [one_smul] at hsx
  rw [neg_one_smul] at hsy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pencil_short_normalized T x y he hd hsx hsy htx hty hbx hby
  exact ⟨x + y, x - y, h1, h2, h3, h4, h5, h6⟩

end BMSZ.Theory.LeviExtension.Effective
