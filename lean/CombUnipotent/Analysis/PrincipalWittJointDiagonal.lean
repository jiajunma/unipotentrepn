import CombUnipotent.Analysis.PrincipalWittMatching
import CombUnipotent.Analysis.HeisenbergTransport

/-! # Simultaneous dilations, including the sign of the vacuum integral -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three.Split
open Real Heisenberg

theorem source_diagonal (r : ℝ) (x : Point 24) :
    (sourceOsc.atPoint (axis r)).sym x = Heisenberg.diagonal (column r) x := by
  have hn : -column r = column (-r) := by
    funext i
    change -(![r,0,-r] (index.symm i).2.1) = ![-r,0,- -r] (index.symm i).2.1
    generalize (index.symm i).2.1 = j
    fin_cases j <;> simp
  rw [source_sym,commute,mul_inv_cancel_right]
  change _ = Point.mk (dilate (-column r) x.q) (dilate (column r) x.p) x.z
  rw [hn,column_dilate,column_dilate,neg_neg]

theorem source_scale (r : ℝ) (u : Model 24) :
    (sourceOsc.atPoint (axis r)).op u = Heisenberg.scale (column r) u :=
  Implementer.positive_diagonal _ _ (source_diagonal r) (polarized.vacuum_positive _) u

theorem commute_sym (t : Coord 2) (g : G) (x : Point 24) :
    (sourceOsc.atPoint g).sym (Heisenberg.diagonal (torus t) x) =
      Heisenberg.diagonal (torus t) ((sourceOsc.atPoint g).sym x) := by
  rw [source_sym,source_sym]
  exact Point.ext (commute_base (-t) _ _) (commute_base t _ _) rfl

theorem diagonal_add {l : ℕ} (a b : Coord l) (x : Point l) :
    Heisenberg.diagonal b (Heisenberg.diagonal a x) = Heisenberg.diagonal (a+b) x := by
  simp only [Heisenberg.diagonal,MulEquiv.coe_mk,Equiv.coe_fn_mk,← dilate_add,neg_add]

theorem source_product (g h : G) (x : Point 24) :
    (sourceOsc.atPoint (g*h)).sym x =
      (sourceOsc.atPoint g).sym ((sourceOsc.atPoint h).sym x) :=
  polarized.sym_mul _ _ _

theorem kak_axis (g : G) :
    ∃ k l : K, g = k.val * axis (cartan.coord g 0) * l.val := cartan_kak g

theorem split_sym (t : Coord 2) (g : G) :
    ∃ k l : K, ∀ x,
      (sourceOsc.atPoint k.val).sym ((sourceOsc.atPoint g).sym
        (Heisenberg.diagonal (torus t) x)) =
      Heisenberg.diagonal (weights t (cartan.coord g 0)) ((sourceOsc.atPoint l.val).sym x) := by
  obtain ⟨k,l,h⟩ := kak_axis g
  have he : k.val⁻¹ * g = axis (cartan.coord g 0) * l.val := by
    conv_lhs => rhs; rw [h]
    rw [← mul_assoc,inv_mul_cancel_left]
  refine ⟨k⁻¹,l,fun x ↦ ?_⟩
  rw [Subgroup.coe_inv,← source_product,he,source_product,commute_sym,
    source_diagonal,diagonal_add]
  rfl

theorem joint_radial (t : Coord 2) (g : G) (u : Model 24) :
    ∃ k l : K, (sourceOsc.atPoint g).op (Heisenberg.scale (torus t) u) =
      (sourceOsc.atPoint k.val).op (Heisenberg.scale (weights t (cartan.coord g 0))
        ((sourceOsc.atPoint l.val).op u)) := by
  obtain ⟨k,l,h⟩ := kak_axis g
  refine ⟨k,l,?_⟩
  conv_lhs => rw [h]
  rw [sourceOsc.mul,sourceOsc.mul,commute_op,source_scale,← scale_add,add_comm]
  rfl

theorem vacuum_signed (p : Pair) :
    osc.vacuum p =
      ((∏ i, RankOne.overlap (weights (coord p.1) (cartan.coord p.2 0) i) : ℝ) : ℂ) := by
  obtain ⟨k,l,h⟩ := joint_radial (coord p.1) p.2 (Vacuum.vector 24)
  rw [osc.vacuum_eq]
  change pairing ((joint p).op _) _ = _
  rw [joint_op,h,(compact_unitary l).2]
  let v := Vacuum.vector 24
  have hi (u : Model 24) : pairing ((sourceOsc.atPoint k.val).op u) v = pairing u v := by
    simpa only [(compact_unitary k).2] using (sourceOsc.atPoint k.val).iso u (Vacuum.vector 24)
  rw [hi]
  simpa only [one_smul,one_mul] using
    vacuum_coefficient (weights (coord p.1) (cartan.coord p.2 0)) 1

theorem vacuum_positive (p : Pair) :
    ∃ b : ℝ, 0 < b ∧ osc.vacuum p = b := by
  refine ⟨_,?_,vacuum_signed p⟩
  exact Finset.prod_pos fun i _ ↦ by rw [RankOne.overlap_eq]; exact exp_pos _

end BMSZ.Analysis.Principal.Model.Witt.Three.Split
