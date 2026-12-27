import CombUnipotent.Cartans.BMatch

/-! # Independence of the inducing term from the chosen representative and coordinates -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

namespace Frame

variable {T A S R I J B G U V : Type} {s r : ℕ} {e : B ⊕ G ≃ Axes T A S R}
  {f : U ⊕ V ≃ Axes I J S R}

private theorem right_square {K : Type} [Group K] (x y z w : K) :
    x * y = y * (z * w * z⁻¹) ↔ x * (y*z) = (y*z) * w := by
  rw [← mul_assoc y,← mul_assoc y,eq_mul_inv_iff_mul_eq,mul_assoc x]

private theorem left_square {K : Type} [Group K] (x y z w b c : K) (h : b*c = w*b) :
    (z*x*z⁻¹) * (z*y*b) = (z*y*b)*c ↔ x*y = y*w := by
  rw [mul_assoc (z*y),h,← mul_assoc (z*y),
    ← mul_assoc (z*x*z⁻¹),← mul_assoc (z*x*z⁻¹),inv_mul_cancel_right,
    mul_left_inj,mul_assoc,mul_assoc z y,mul_right_inj]

variable (p : T ≃ I) (q : A ≃ J) (b : B ≃ U) (c : G ≃ V)
  (v : Frame e) (z : Frame f) (d : RealWeyl I J S R)

theorem match_square (h : d • v.data.reindex p.symm q.symm = z.data)
    (u : IntegralWeyl U V) (hu : z.chart * block f u =
      realIncl d * rename (axisMap S R p q) v.chart * adjust e f p q b c)
    (w : IntegralWeyl B G) (g : RealWeyl T A S R) :
    v.Returns w g ↔ z.Returns (u * transport b c w * u⁻¹) (d * moveReal p q g * d⁻¹) := by
  apply and_congr
  · rw [← h, mul_smul,inv_smul_smul,mul_smul,(MulAction.injective d).eq_iff,
      ← Assignment.reindex_smul]
    exact (Assignment.reindex_injective p q).eq_iff.symm
  · rw [map_mul (block f),map_mul (block f),map_inv (block f),right_square,hu,
      map_mul realIncl,map_mul realIncl,map_inv realIncl,moveReal_incl,
      left_square _ _ _ _ _ _ (adjust_square e f p q b c w),← map_mul,← map_mul]
    exact (signedCongr (axisMap S R p q)).injective.eq_iff.symm

variable {e' : B ⊕ G ≃ Axes T A (Fin s) (Fin r)} {f' : U ⊕ V ≃ Axes I J (Fin s) (Fin r)}
  [Fintype T] [Fintype I] (v' : Frame e') (z' : Frame f')
  (d' : RealWeyl I J (Fin s) (Fin r))

def matchFrames (h : d' • v'.data.reindex p.symm q.symm = z'.data) :
    Comparison v' z' (transport b c) where
  normal g := d' * moveReal p q g * d'⁻¹
  onto := (MulAut.conj d').surjective.comp (moveReal_surjective p q)
  shift := (match_exists p q b c v' z' d' h).choose
  square := match_square p q b c v' z' d' h _ (match_exists p q b c v' z' d' h).choose_spec
  sign g := by
    rw [← moveReal_sign p q g]
    let ψ := imaginaryChar I J s r
    change ψ _ = ψ (moveReal p q g)
    rw [map_mul,map_mul,mul_comm (ψ d'),mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem orbit_character [Fintype B] [Fintype G] [Fintype U] [Fintype V]
    (h : ∃ d : RealWeyl I J (Fin s) (Fin r), d • v'.data.reindex p.symm q.symm = z'.data)
    (w : IntegralWeyl B G) :
    v'.orbitLine.induced.character w = z'.orbitLine.induced.character (transport b c w) := by
  obtain ⟨d,hd⟩ := h
  exact (matchFrames p q b c v' z' d hd).character w

end Frame

end BMSZ.Counting.CartanB
