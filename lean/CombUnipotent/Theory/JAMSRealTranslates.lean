import CombUnipotent.Theory.JAMSSplitGeneration
import CombUnipotent.Theory.JAMSLinear
import CombUnipotent.Theory.JAMSFiniteTranslate

/-! # Both components of the real general linear group in size two -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Matrix Orbit SplitCenter

def reflectGL : RealGL 2 :=
  GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by rw [reflection_det] <;> exact neg_ne_zero.mpr one_ne_zero)

def representative : Bool → RealGL 2
  | false => 1
  | true => reflectGL

theorem representative_square (i : Bool) : representative i * representative i = 1 := by
  cases i
  · exact one_mul _
  · exact Units.ext reflection_square

theorem representative_det (i : Bool) :
    (representative i).val.det = if i then -1 else 1 := by
  cases i
  · exact det_one
  · exact reflection_det

theorem component_perm (g : RealGL 2) :
    ∃ e : Equiv.Perm Bool, ∀ i,
      0 < (representative i * g * representative (e i)).val.det := by
  let e : Equiv.Perm Bool := if 0 < g.val.det then Equiv.refl Bool else Equiv.swap false true
  refine ⟨e, fun i ↦ ?_⟩
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul]
  refine positive_double_sign _ _ _ ?_ (GeneralLinearGroup.det_ne_zero g) ?_
  · cases i <;> simp [representative_det]
  · by_cases h : 0 < g.val.det <;> cases i <;> simp [e, h, representative_det]

variable {xs : DualPart} {X : Action (RealGL 2)}

/-- Positive dilations are in the kernel of the actual action. -/
theorem positive_mem_up_to_action (h : SpecialA realMatrix xs X) (g : RealGL 2)
    (hg : 0 < g.val.det) : ∃ u ∈ generated, X.act g = X.act u := by
  let r := (Real.sqrt g.val.det)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hg)
  let z := dilation ℝ 2 (Real.log r)
  have hz : z.val = Matrix.scalar (Fin 2) r := by
    dsimp only [z]
    rw [dilation_val, Real.exp_log hr] <;> rfl
  refine ⟨z * g, determinant_one_mem _ ?_, ?_⟩
  · rw [Units.val_mul, det_mul, hz, scalar_det_two]
    exact positive_scale_det _ hg
  · rw [map_mul, real_scalar h r hr z hz, one_mul]

theorem real_translates (h : SpecialA realMatrix xs X) :
    FiniteTranslates X generated representative := by
  refine ⟨⟨false, rfl⟩, fun g ↦ ?_⟩
  obtain ⟨e, he⟩ := component_perm g
  refine ⟨e, fun i ↦ ?_⟩
  obtain ⟨u, hu, hact⟩ := positive_mem_up_to_action h _ (he i)
  refine ⟨u, hu, ?_⟩
  rw [map_mul X.act u, ← hact, ← map_mul, mul_assoc, representative_square, mul_one]

end BMSZ.Theory.Paper.JAMS.RankTwo
