import CombUnipotent.Cartans.RealFrameQReindex

/-! # Conjugacy by the same real matrix under source reindexing -/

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
variable {m : ℕ} {J : Type} (j : J ≃ G) (σ : SignedPerm G) (p : I t s r ≃ Fin m)

variable (x y : Marked C M e o) (w : CartanSp.Cross B J)

theorem reindex_criterion (g : H T × L) :
    (y.reindex j σ p).read * block (order e j) w =
        realMap _ M.φ g * (x.reindex j σ p).read ↔
      y.read * block e (localAction j σ w) = realMap _ M.φ g * x.read := by
  rw [read_reindex,read_reindex,mul_assoc,action_square,← mul_assoc,← mul_assoc,mul_left_inj]

theorem reindex_via (f : V ≃ₗ[ℂ] V) :
    (x.reindex j σ p).Via (y.reindex j σ p) w f ↔ x.Via y (localAction j σ w) f := by
  constructor
  · intro h
    obtain ⟨g,hg,_⟩ := read_via _ _ _ h
    exact (x.via_iff y _ h.1 (g := g) hg).mpr
      ((reindex_criterion j σ p x y w g).mp ((via_iff _ _ w h.1 hg).mp h))
  · intro h
    obtain ⟨g,hg,_⟩ := read_via _ _ _ h
    refine ((x.reindex j σ p).via_iff (y.reindex j σ p) _ h.1 (g := g) hg).mpr ?_
    exact (reindex_criterion j σ p x y w g).mpr ((x.via_iff y _ h.1 hg).mp h)

theorem reindex_related :
    (x.reindex j σ p).Related (y.reindex j σ p) w ↔ x.Related y (localAction j σ w) :=
  exists_congr (reindex_via j σ p x y w)

end Marked

end BMSZ.Counting.CartanQ.Langlands
