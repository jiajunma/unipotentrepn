import CombUnipotent.Cartans.RealFrameQTranslate

/-! # Changing the marked representatives of a real cross-action arrow -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

namespace Marked
variable (x y : Marked C M e o) (a b w : CartanSp.Cross B G)

theorem translated_test (g : H T × L) :
    (y.translated b).read * block e w = realMap _ M.φ g * (x.translated a).read ↔
      y.read * block e (b⁻¹ * w * a) = realMap _ M.φ g * x.read := by
  rw [read_translated,read_translated,map_mul,map_mul,map_inv,
    ← mul_assoc (realMap _ M.φ g),eq_mul_inv_iff_mul_eq]
  simp only [mul_assoc]

theorem translated_via (f : V ≃ₗ[ℂ] V) :
    (x.translated a).Via (y.translated b) w f ↔ x.Via y (b⁻¹*w*a) f := by
  constructor
  · intro h
    obtain ⟨g,hg,_⟩ := read_via _ _ _ h
    exact (x.via_iff y _ h.1 (g := g) hg).mpr
      ((x.translated_test y a b w g).mp ((via_iff _ _ w h.1 hg).mp h))
  · intro h
    obtain ⟨g,hg,_⟩ := read_via _ _ _ h
    refine ((x.translated a).via_iff (y.translated b) _ h.1 (g := g) hg).mpr ?_
    exact (x.translated_test y a b w g).mpr ((x.via_iff y _ h.1 hg).mp h)

theorem translated_related :
    (x.translated a).Related (y.translated b) w ↔ x.Related y (b⁻¹*w*a) :=
  exists_congr (x.translated_via y a b w)

end Marked

end BMSZ.Counting.CartanQ.Langlands
