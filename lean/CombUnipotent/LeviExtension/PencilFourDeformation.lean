import CombUnipotent.LeviExtension.PencilFourSign
import CombUnipotent.LeviExtension.PencilFourAmbient
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The pencil deformation remains in Q.p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The pencil deformation remains in Q.p. -/
theorem pencil_four_deformation (he : Q.ε = -1) (hd : Q.d = -1) (ht : T ∈ Q.p)
    (hs : Q.S u = v) :
    ∀ z : ℂ, T + z • pencilFourSlope Q T u v + z ^ 2 • pencilFourTail Q u v ∈ Q.p := by
  have hslope : pencilFourSlope Q T u v ∈ Q.p :=
    pencil_four_sign (Q := Q) (T := T) (u := u) (v := v)
      (he := he) (hd := hd) (ht := ht) (hs := hs)
  have htail : pencilFourTail Q u v ∈ Q.p :=
    pencil_four_ambient (Q := Q) (u := u) (v := v)
      (he := he) (hd := hd) (hs := hs)
  have hadd : ∀ X Y : End ℂ V, X ∈ Q.p → Y ∈ Q.p → X + Y ∈ Q.p := by
    intro X Y hX hY
    refine ⟨?_, ?_⟩
    · intro x y
      have hXg := hX.1 x y
      have hYg := hY.1 x y
      simp only [LinearMap.add_apply, map_add]
      linear_combination hXg + hYg
    · intro x
      have hXS := hX.2 x
      have hYS := hY.2 x
      simp only [LinearMap.add_apply, map_add, hXS, hYS, neg_add]
  have hsmul : ∀ (c : ℂ) (X : End ℂ V), X ∈ Q.p → c • X ∈ Q.p := by
    intro c X hX
    refine ⟨?_, ?_⟩
    · intro x y
      have hXg := hX.1 x y
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      linear_combination c * hXg
    · intro x
      have hXS := hX.2 x
      simp only [LinearMap.smul_apply, map_smul, hXS, smul_neg]
  intro z
  have h1 := hsmul z _ hslope
  have h2 := hsmul (z ^ 2) _ htail
  exact hadd _ _ (hadd _ _ ht h1) h2

end BMSZ.Theory.LeviExtension.Effective
