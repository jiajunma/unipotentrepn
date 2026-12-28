import CombUnipotent.Theory.WavefrontBoundaryWeight

/-! # The change of weight for a variable conjugation -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}

theorem frameDensity_correct (hd : finrank ℝ (orbitTangent C X) = Fintype.card ι)
    (v : ι → orbitTangent C X) (g : C.realGroup) (ht : 0 < t)
    {L : Module.End ℝ (Chart V)} (hL : ∀ w, L w - w ∈ orbitTangent C X) :
    frameDensity (scaledAd C X g ht ∘ (L.restrict (displacement_mem hL) ∘ v)) =
      t ^ Fintype.card ι * |LinearMap.det L| * frameDensity v := by
  rw [frameDensity_scaledAd,frameDensity_comp hd v,det_restrict_displacement hL,mul_assoc]

theorem frameDensity_same (h : Y = X) {v : ι → orbitTangent C X}
    {w : ι → orbitTangent C Y} (hw : ∀ i, (w i).val = (v i).val) :
    frameDensity w = frameDensity v := by
  subst Y
  exact congrArg frameDensity (funext fun i ↦ Subtype.ext (hw i))

theorem jacobian_at_center (hx : RealElement C X) (g : C.realGroup) (ht : 0 < t)
    {L : Module.End ℝ (Chart V)} (hL : ∀ w, L w - w ∈ orbitTangent C X)
    (he : t ^ 2 • g.val.conj X = X)
    (hv : ∀ w ∈ orbitTangent C X, t ^ 2 • adMatrix g (L w) = w) :
    t ^ finrank ℝ (orbitTangent C X) * |LinearMap.det L| = 1 := by
  let b := Module.finBasis ℝ (orbitTangent C X)
  have hd := Fintype.card_fin (finrank ℝ (orbitTangent C X))
  have hm := frameDensity_correct hd.symm b g ht hL
  have hw : frameDensity b = liouville C X b := by
    have e : frameMatrix b = BilinForm.toMatrix b (kirillov C X) := by
      ext i j
      rw [BilinForm.toMatrix_apply]
      rfl
    rw [frameDensity,e,liouville]
  rw [frameDensity_same he (v := b) (fun i ↦ hv _ (b i).prop),hd,hw] at hm
  apply mul_right_cancel₀ (liouville_pos hx b).ne'
  exact hm.symm.trans (one_mul _).symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
