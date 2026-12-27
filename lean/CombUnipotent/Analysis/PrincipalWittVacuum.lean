import CombUnipotent.Analysis.PrincipalWittOscillator

/-! # The vacuum in a real polarization and the signed diagonal exponents -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj)

variable {s : Form}

theorem exponent_pack (x : Column) :
    Vacuum.exponent (QuaternionAxes.pack x) = - dot x x / 2 := by
  simp only [Vacuum.exponent,pow_two]
  exact congrArg (fun a : ℝ ↦ -a/2) (QuaternionAxes.pack_dot x x)

theorem op_compact (k : K s) :
    op (k : Iso s) (Vacuum.vector 8) = Vacuum.vector 8 := by
  ext y
  obtain ⟨x,rfl⟩ := QuaternionAxes.pack.surjective y
  rw [op_apply,position_pack,Vacuum.vector_apply,Vacuum.vector_apply,exponent_pack,exponent_pack,
    ← Subgroup.coe_inv,dot_compact]

def exponents (t : ℝ) : Coord 8 :=
  fun i ↦ if i.val < 4 then t else -t

theorem exponents_sum (t : ℝ) : ∑ i, exponents t i = 0 := by
  simp [exponents,Fin.sum_univ_succ]

theorem exponents_factor (t : ℝ) : factor (exponents t) = 1 := by
  simp [factor,exponents_sum]

theorem position_a (s : Form) (t : ℝ) (x : Coord 8) :
    position ((matrices s).plane.a t)⁻¹ x = dilate (exponents t) x := by
  let D := (matrices s).plane
  have he : (D.a t)⁻¹ = D.a (-t) := inv_eq_of_mul_eq_one_right
    (by rw [D.a_mul,add_neg_cancel,D.a_zero])
  obtain ⟨q,rfl⟩ := QuaternionAxes.pack.surjective x
  change position (D.a t)⁻¹ _ = _
  rw [he,position_pack,act_a]
  funext i
  change Fin (4+4) at i
  cases i using Fin.addCases <;> simp only [dilate,exponents,QuaternionAxes.pack_left,
    QuaternionAxes.pack_right,Fin.val_castAdd,Fin.val_natAdd,PiLp.smul_apply,smul_eq_mul]
    <;> split <;> first | rfl | omega

theorem op_a (s : Form) (t : ℝ) (u : Model 8) :
    op ((matrices s).plane.a t) u = scale (exponents t) u := by
  ext x
  rw [op_apply,position_a,scale_apply,exponents_factor,one_mul]

theorem overlap_product (t : ℝ) :
    (∏ i, RankOne.overlap (exponents t i)) = exp (-4 * log (cosh t)) := by
  have h (i : Fin 8) : RankOne.overlap (exponents t i) = exp (-log (cosh t)/2) := by
    rw [RankOne.overlap_eq,exponents]; split <;> simp
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← exp_natCast_mul]
  congr 1
  norm_num
  ring

theorem vacuum_a (s : Form) (t : ℝ) :
    (osc s).vacuum ((matrices s).plane.a t) = (exp (-4 * log (cosh t)) : ℝ) := by
  rw [Oscillator.vacuum_eq]
  change pairing (op _ _) _ = _
  rw [op_a]
  simpa only [one_smul,one_mul,overlap_product] using vacuum_coefficient (exponents t) 1

theorem vacuum_radial (g : Iso s) :
    (osc s).vacuum g =
      (exp (-4 * log (cosh ((matrices s).plane.radial g))) : ℝ) := by
  obtain ⟨k,l,he⟩ := kak s g
  let a := (matrices s).plane.a ((matrices s).plane.radial g)
  rw [← vacuum_a s,Oscillator.vacuum_eq,Oscillator.vacuum_eq]
  conv_lhs => rw [he,(osc s).mul,(osc s).mul]
  change pairing (op k.val (op a (op l.val (Vacuum.vector 8)))) _ = pairing (op a _) _
  rw [op_compact l]
  conv_lhs => rhs; rw [← op_compact k]
  rw [op_iso]

abbrev a (s : Form) (t : ℝ) := (matrices s).plane.a t

theorem momentum_a (s : Form) (t : ℝ) (p : Column) :
    momentum (a s t) p = (exp (-t) • p.1,exp t • p.2) := by
  have e : contragredient (a s t) = a s (-t) := by
    rw [contragredient,a,commute,mul_assoc,mul_inv_cancel,mul_one]
  rw [momentum,e,a,act_a,neg_neg]

theorem sym_a (s : Form) (t : ℝ) (q p : Column) (z : ℝ) :
    sym (a s t) (axis q p z) =
      axis (exp t • q.1,exp (-t) • q.2) (exp (-t) • p.1,exp t • p.2) z := by
  rw [sym_axis,momentum_a,a,act_a]

theorem compact_point (k : K s) (q p : Coord 8) (z : ℝ) :
    sym k.val ⟨q,p,z⟩ = ⟨position k.val q,position k.val p,z⟩ := by
  obtain ⟨x,rfl⟩ := QuaternionAxes.pack.surjective q
  obtain ⟨y,rfl⟩ := QuaternionAxes.pack.surjective p
  change sym k.val (axis x y z) = _
  rw [sym_axis,momentum_compact,position_pack,position_pack]
  rfl

theorem lift_compact_frame (k : K s) : (lift (k : Iso s)).UnitaryFrame := by
  intro v
  obtain ⟨q,rfl⟩ := (position k.val).surjective v
  refine ⟨q,0,?_,?_⟩
  · intro t
    change sym k.val ⟨t • q,t • (0 : Coord 8),0⟩ = _
    simp [compact_point,qline]
  · intro t
    change sym k.val ⟨t • -(0 : Coord 8),t • q,0⟩ = _
    simp [compact_point,pline]

end BMSZ.Analysis.Principal.Model.QMat
