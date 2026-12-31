import CombUnipotent.LeviExtension.IncidencePathPoint
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.Analysis.IntegralThetaRegular
import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # Transport Below along the middle identification and quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {xs : DualPart} {Z T : End ℂ V} {a : ℂ} {y : End ℂ (middle Q E)} {g : G}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- Transport Below along the middle identification and quotient. -/
theorem pencil_special_projection {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {xs : DualPart} {Z : End ℂ V} {y : End ℂ (middle Q E)} (ht : Z ∈ Q.g) (hi : ∀ x ∈ E, Z x ∈ E) (hmid : ∀ x : middle Q E, Z x = (y x : V)) (hb : Below y xs) : ∀ i, residualRank Q Z E i ≤ ranks xs i := by
  have hmidbelow : Below (hE.mid ht hi) xs := by
    rw [incidence_path_map hE ht hi hmid]
    exact hb
  intro i
  have hpow : powerRank (hE.mid ht hi) i =
      powerRank (quotientEnd hi (stable_perp ht hi)) i := by
    apply Jordan.ranks_of_similar (f := hE.middleEquiv)
    intro x
    change _ = hE.middleEquiv (hE.middleEquiv.symm _)
    rw [LinearEquiv.apply_symm_apply]
    rfl
  calc
    residualRank Q Z E i =
        powerRank (quotientEnd hi (stable_perp ht hi)) i :=
      (quotient_rank hi (stable_perp ht hi) i).symm
    _ = powerRank (hE.mid ht hi) i := hpow.symm
    _ ≤ (xs.drop i).sum := hmidbelow i
    _ = ranks xs i := rfl

end BMSZ.Theory.LeviExtension.Effective
