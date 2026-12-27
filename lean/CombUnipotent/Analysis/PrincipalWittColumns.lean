import CombUnipotent.Analysis.PrincipalWittPacking

/-! # The source acts on both columns and preserves the polarization -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three.Split
open Heisenberg Real

def linear (g : G) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.ofContinuousLinearMap g.val.1 g.val.2
    (ContinuousLinearMap.ext g.property.right) (ContinuousLinearMap.ext g.property.left)

def base (g : G) : Coord 24 ≃L[ℝ] Coord 24 :=
  (pack.symm.trans ((linear g).prodCongr (linear g))).trans pack

theorem base_pack (g : G) (x : V) : base g (pack x) = pack (g x.1,g x.2) := by
  simp only [base,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.prodCongr_apply]
  rfl

theorem base_mul (g h : G) (x : Coord 24) : base (g*h) x = base g (base h x) := by
  obtain ⟨x,rfl⟩ := pack.surjective x
  simp only [base_pack,datum.mul_apply]

theorem base_one (x : Coord 24) : base 1 x = x := by
  obtain ⟨x,rfl⟩ := pack.surjective x
  simp only [base_pack,datum.one_apply]

theorem base_cont (x : Coord 24) : Continuous fun g ↦ base g x := by
  obtain ⟨x,rfl⟩ := pack.surjective x
  simp only [base_pack]
  exact pack.continuous.comp ((g_cont x.1).prodMk (g_cont x.2))

theorem paired (g : G) (x y : Coord 24) :
    dot (base g x) (base weyl (base g y)) = dot x (base weyl y) := by
  obtain ⟨x,rfl⟩ := pack.surjective x
  obtain ⟨y,rfl⟩ := pack.surjective y
  simp only [base_pack,pack_dot]
  exact congrArg₂ (·+·) (datum.skew g x.1 y.1) (datum.skew g x.2 y.2)

def motion (g : G) : Cotangent 24 where
  base := base g
  fiber := base (weyl * g * weyl⁻¹)
  adj p q := by
    rw [dot_comm,dot_comm p,base_mul,base_mul,paired]
    rw [← base_mul,mul_inv_cancel,base_one]
  volume_base := volume_form _ (base weyl) (paired g)

def polarized : Polarized G 24 where
  motion := motion
  one := base_one
  mul := base_mul
  cont := base_cont

def sourceOsc : Oscillator G 24 := polarized.oscillator

theorem compact_unitary (k : K) :
    (sourceOsc.atPoint k.val).UnitaryFrame ∧
    (sourceOsc.atPoint k.val).op (Vacuum.vector 24) = Vacuum.vector 24 := by
  apply polarized.orthogonal
  intro x y
  obtain ⟨x,rfl⟩ := pack.surjective x
  obtain ⟨y,rfl⟩ := pack.surjective y
  change dot (base k.val (pack x)) (base k.val (pack y)) = _
  simp only [base_pack,pack_dot,(datum.mem_K k.val).mp k.property]

theorem source_sym (g : G) (h : Point 24) :
    (sourceOsc.atPoint g).sym h =
      ⟨base g h.q,base (weyl*g*weyl⁻¹) h.p,h.z⟩ := rfl

theorem source_op (g : G) (u : Model 24) (x : Coord 24) :
    (sourceOsc.atPoint g).op u x = u (base g⁻¹ x) := by
  change (polarized.motion g).op u x = _
  rw [Cotangent.op_apply,polarized.inverse]
  rfl

end BMSZ.Analysis.Principal.Model.Witt.Three.Split
