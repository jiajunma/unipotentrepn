import CombUnipotent.Theory.TypeACases

/-! # Conditional type A classification with no counting assumption -/

noncomputable section

namespace BMSZ.Theory.A
open Orbit TypeA Counting Counting.JInduction Counting.Continuation Counting.Symmetric
open scoped Classical

variable {xs g b : DualPart} {p : ℕ} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}

namespace Linear
variable (L : Linear)

theorem count (w : L.model.Witness) (h : L.Cartans) :
    Nat.card L.model.U = Nat.card (Paint L.quaternionic (diagram L.rows L.sorted)) := by
  unfold Cartans at h
  rw [Paint]
  split
  · next hq =>
    rw [ite_eq_left hq] at h
    exact quaternionic_count w.evaluation h.some
  · next hq =>
    rw [ite_eq_right hq] at h
    exact real_count w.evaluation h.some

theorem classification (w : L.model.Witness) (h : L.Cartans) (hv : L.Vogan) :
    Function.Bijective L.parameter := by
  have : Finite (Paint L.quaternionic (diagram L.rows L.sorted)) :=
    Finite.of_injective _ hv
  exact TypeA.complete hv (L.count w h).symm

end Linear

namespace Unitary
variable (P : Unitary hs cv pq)

theorem count (w : P.model.Witness) (h : P.Cartans) :
    Nat.card P.model.U = unitaryCount cv xs pq :=
  unitary_count w.evaluation h P.positive

theorem wavefront_bijective (w : P.model.Witness) (hg : Good cv xs) (t : P.TopCells) :
    ∃ f : P.model.U ≃ SignFixed (diagram xs hs) pq,
      ∀ u o, P.wf u = P.cl o ↔ f u = o := by
  obtain ⟨F⟩ := P.wavefront t w
  exact F.thm_7_5 w.basal hg

end Unitary

namespace Reduction
variable (J : Reduction)

theorem classify (w : J.full.model.Witness) (v : J.good.model.Witness)
    (hf : J.full.Cartans) (hg : J.good.Cartans) (ht : J.good.TopCells)
    (hl : J.Lands) (hb : J.Barbasch) :
    ∃ f : J.good.model.U ≃ J.full.model.U, ∀ x y, J.relates x y ↔ f x = y := by
  choose f hits unique using hl
  obtain ⟨F⟩ := J.good.wavefront ht v
  have bar : WavefrontInduction J.s J.pq J.good.cl J.good.wf J.full.topWF f :=
    ⟨fun x ↦ (hb _ _ (hits x)).1,fun x ↦ (hb _ _ (hits x)).2⟩
  have hi := Symmetric.thm_2_16 w.evaluation hf hg J.full.positive
    J.fits.1 J.fits.2 F v.basal bar
  refine ⟨Equiv.ofBijective f hi,fun x y ↦ ⟨fun he ↦ (unique x y he).symm,?_⟩⟩
  rintro rfl
  exact hits x

end Reduction

end BMSZ.Theory.A
