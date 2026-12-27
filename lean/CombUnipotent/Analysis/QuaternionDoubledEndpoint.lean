import CombUnipotent.Analysis.QuaternionDoubledWall

/-! # The fourth clause of Proposition 7.4 from one single-ray upper bound -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

open BMSZ.Analysis.Positive.Rallis QuaternionicBoundary
open QuotientDual

variable {p q : Seminorm ℂ Lift} {c : ℝ} (I : Integral p q c)

def matrix (y : QFour.G) := CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (osc.move.left y)

abbrev seed := pureTensor (1 : ℂ) (Vacuum.vector 16)

theorem seed_value (y : Ostar) :
    ‖Pairing.reduce I.form (I.form.ker.mkQ (matrix (embed y) seed))
      (I.form.flip.ker.mkQ seed)‖ = oppositeLift QMat.spCoord QMat.orthCoord y := by
  rw [matrix,seed,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,
    Pairing.reduce_mk,I.formula]
  have he (g : Sp) :
      trivialCoeff g 1 1 * osc.coeff (1,g) (osc.move.left (embed y) (Vacuum.vector 16))
        (Vacuum.vector 16) = (oppositeTerm QMat.spCoord QMat.orthCoord (g,y) : ℂ) := by
    rw [← osc.move.first,show trivialCoeff g 1 1 = 1 by simp [trivialCoeff],one_mul]
    exact (restriction y g).trans (QMat.integrand_eq g y)
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.norm_real]
  exact Real.norm_of_nonneg (opposite_nonneg _ _ y)

variable {Ξ : Coord 2 → ℝ}

theorem incompatible (hu : Upper Ξ)
    {μ η a : ℝ} {L : Coord 1 → ℝ} (hd : -4 < μ + η) (ha : 0 ≤ a)
    (hL : IsBounded 2 μ outsideXi L)
    (h1 : ∀ y, 1 ≤ a * L (QMat.orthCoord.coord y)) :
    ¬ Nonempty (ReducedBound I.form matrix QFour.coord 2 η Ξ) := by
  rintro ⟨B⟩
  obtain ⟨V,hV,hpos,hW⟩ := hu.control B.growth
  let x := I.form.ker.mkQ seed
  let z := I.form.flip.ker.mkQ seed
  apply opposite_no_pair QMat.spCoord QMat.orthCoord (QMat.sp.scale_pos _ _)
    (QMat.orth.scale_pos _ _) (QMat.sp.inner_meas _ _) (QMat.orth.outer_meas _ _)
    QMat.orthHC (refHC 3) hd hL hV hpos
    (mul_nonneg ha (mul_nonneg (apply_nonneg B.P x) (apply_nonneg B.Q z)))
  intro y
  have hb := B.estimate (embed y) x z
  dsimp only [x,z] at hb
  rw [B.act_mk,seed_value,coord_embed] at hb
  have h := hb.trans (mul_le_mul_of_nonneg_left (hW y)
    (mul_nonneg (apply_nonneg B.P _) (apply_nonneg B.Q _)))
  have hh := mul_le_mul (h1 y) h (opposite_nonneg _ _ y) (zero_le_one.trans (h1 y))
  rw [one_mul] at hh
  exact hh.trans_eq (by dsimp only [x,z,QMat.embedded]; ring)

theorem full_wall (hl : Lower Ξ) (hu : Upper Ξ) :
    ∃ (p q : Seminorm ℂ Lift) (c : ℝ) (I : Integral p q c), 0 < c ∧
      Sharp target I geometry 2 (-3) Ξ ∧
      ¬ ConvergentPair outsideGeometry geometry 2 4 outsideXi Ξ
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ)
          (target.onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨p,q,c,I,hc,h,_⟩ :=
    QMat.reverse_full QMat.pairFrames QMat.pairSpherical (refHC 0) QFour.coord QFour.coord_one
      embed coord_embed frames restriction
  have hs : IsGreatest {η : ℝ | Nonempty (ReducedBound I.form matrix QFour.coord 2 η Ξ)} (-3) := by
    refine ⟨?_,fun η hη ↦ ?_⟩
    · obtain ⟨L⟩ := h.1
      exact ⟨⟨L.act,L.act_mk,L.P,L.Q,L.hp,L.hq,L.majorant,L.pos,hl.control L.growth,L.estimate⟩⟩
    · by_contra! he
      apply incompatible I hu (μ := -1) (η := η) (a := 1) _ zero_le_one
        (trivial_input QMat.orthHC) (fun _ ↦ by simp) hη
      linarith
  have hx : Sharp target I geometry 2 (-3) Ξ := (sharp_iff target I geometry hl.pos).mpr hs
  refine ⟨p,q,c,I,hc,hx,?_⟩
  rintro ⟨μ,η,hμ,h₁,h₂⟩
  obtain ⟨L,a,b,_,hL,_,_,hb⟩ := h₁.control QMat.orthHC.pos
  refine incompatible I hu (hμ.trans_le (add_le_add le_rfl (hx.1.2 h₂)))
    (mul_nonneg (apply_nonneg a 1) (apply_nonneg b 1)) hL (fun y ↦ ?_) hs.1
  simpa using! hb y 1 1


end BMSZ.Analysis.Principal.Model.Doubled
