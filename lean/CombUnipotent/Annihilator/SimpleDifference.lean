import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.NegativeWords
import CombUnipotent.Annihilator.SimpleLowering

/-! # Subtracting a simple root from a different positive root -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem not_split (a : R.simples) (b c : R.positive) : a.val.val ≠ b.val + c.val :=
  fun h ↦ a.prop.2 ⟨b,c,⟨0,by simp⟩,⟨0,by simp⟩,h⟩

theorem fixed_triple (a : R.positive) :
    ∃ e, B.HasRoot a.val e ∧ IsSl2Triple (R.coroot a.val).val e (R.negative a) := by
  have p := (R.root_pair a.val a.prop).choose_spec.choose_spec
  refine ⟨_,p.1,?_,p.2.2,?_,?_⟩
  · intro h0
    have hn : R.coroot a.val = 0 := Subtype.ext h0
    have := R.pair _ a.prop
    rw [hn,map_zero] at this
    norm_num at this
  · rw [p.1.2 _,R.pair _ a.prop,two_smul,two_smul]
  · rw [(R.negative_root a).2 _,LinearMap.neg_apply,R.pair _ a.prop,neg_smul,two_smul,two_smul]

theorem simple_difference (a : R.simples) (b : R.positive) (hne : b ≠ a.val)
    (hp : 0 < (b.val (R.coroot a.val.val)).re) :
    ∃ c : R.positive, c.val = b.val - a.val.val ∧ c ≠ a.val := by
  obtain ⟨e,_,t⟩ := R.fixed_triple a.val
  obtain ⟨x,_,hx,_,_⟩ := R.root_pair _ b.prop
  have hn : ⁅R.negative a.val,x⁆ ≠ 0 := by
    intro he
    have v : t.symm.HasPrimitiveVectorWith x (-(b.val (R.coroot a.val.val))) :=
      ⟨hx.1,by rw [neg_lie,hx.2 _,neg_smul],he⟩
    obtain ⟨k,hk⟩ := v.exists_nat
    have hr := congrArg Complex.re hk
    rw [Complex.neg_re,Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn' : ⁅x,R.negative a.val⁆ ≠ 0 := fun e' ↦ hn (by rw [← lie_skew,e',neg_zero])
  obtain ⟨c,hc,hr⟩ := R.bracket_off_simple a b hne hx (R.negative_root a.val) hn'
  refine ⟨c,?_,hc⟩
  apply LinearMap.ext
  intro H
  apply smul_left_injective ℂ hn'
  change c.val H • ⁅x,R.negative a.val⁆ = (b.val - a.val.val) H • ⁅x,R.negative a.val⁆
  rw [← hr.2 H,leibniz_lie,hx.2 H,(R.negative_root a.val).2 H,smul_lie,lie_smul,
    LinearMap.neg_apply,LinearMap.sub_apply,sub_eq_add_neg,add_smul]

end Flag.Roots
end BMSZ.Counting.Continuation.AV
