import CombUnipotent.Theory.GoodDoubleMomentWeight

/-! # Full triple tensors and all fixed slices, including both identities -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis MeasureTheory
open scoped Classical

variable {E F U V J Z : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    {H G L : Type} [MeasurableSpace H] [MeasurableSpace G] [MeasurableSpace L]
    {dh : Measure H} {dg : Measure G} {ν : Measure L}
    {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
    {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
    (P : Controlled A a) (Q : Controlled B b) (D : Controlled C d)
    (I : DoubleIntegral dh dg A B C)

include P Q D in
theorem slice {k : L → H × G} {t b' : H × G → ℝ}
    (hk : Measurable k) (ht : Measurable t)
    (he : ∀ z, b' z = Real.exp (t z) * b z)
    (hi : Integrable (fun i ↦ a (k i).2 * b' (k i) * d (k i).1) ν) :
    Nonempty (Weighted ν (t ∘ k) (I.integrand ∘ k)) := by
  obtain ⟨p,q,hp,hq,h⟩ := along (ν := ν) P Q D I hk
  refine weighted hp hq (ht.comp hk) hi (fun x y ↦ (h x y).1) ?_
  intro i x y
  exact (mul_le_mul_of_nonneg_left ((h x y).2 i) (Real.exp_pos (t (k i))).le).trans_eq
    (by rw [he]; ring)

structure All (dh : Measure H) (dg : Measure G) (t : H × G → ℝ)
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (K : H × G → Pairing X Y) : Prop where
  joint : Nonempty (Weighted (dh.prod dg) t K)
  first : ∀ h, Nonempty (Weighted dg (fun g ↦ t (h,g)) (fun g ↦ K (h,g)))
  reverse : ∀ g, Nonempty (Weighted dh (fun h ↦ t (h,g)) (fun h ↦ K (h,g)))

include P Q D in
theorem all {t b' : H × G → ℝ} (ht : Measurable t)
    (he : ∀ z, b' z = Real.exp (t z) * b z) (hi : DoubleBounds dh dg a b' d) :
    All dh dg t I.integrand := by
  refine ⟨slice P Q D I measurable_id ht he hi.both,fun h ↦ ?_,fun g ↦ ?_⟩
  · exact slice P Q D I (k := fun g ↦ (h,g))
      (measurable_const.prodMk measurable_id) ht he ((hi.first h).mul_const (d h))
  · apply slice P Q D I (k := fun h ↦ (h,g)) (measurable_id.prodMk measurable_const) ht he
    simpa only [mul_assoc] using (hi.reverse g).const_mul (a g)

end BMSZ.Theory.GoodDoubleMoment
