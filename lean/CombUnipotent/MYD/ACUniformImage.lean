import CombUnipotent.MYD.ACUniformPacket
import CombUnipotent.MYD.QuasiCriterionLabels

/-! # The single-diagram image in Theorem 5.3 is a separate condition -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting Quaternionic
variable {xs : DualPart} {s : Kind} {z : Signs}

/-- One admissible diagram of the prescribed signature and BV shape. -/
def singleCycleFibre (xs : DualPart) (s : Kind) (z : Signs) : Set CycleValue :=
  if quaternionic s then Sum.inr '' Fibre s (bvCols xs (root s)) z
  else Sum.inl '' DiagramFibre xs (root s) z

theorem labelCycle_range_star (h : OrbitInput xs (root s)) (hq : quaternionic s) (z : Signs) :
    Set.range (labelCycle h z) = singleCycleFibre xs s z := by
  rw [singleCycleFibre,ite_eq_left hq]
  ext L
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(starEquiv h hq z t).prop,(labelCycle_star h hq z t).symm⟩
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨t,ht⟩ := (starEquiv h hq z).surjective ⟨Y,hY⟩
    exact ⟨t,by rw [labelCycle_star h hq,ht]⟩

/-- Over all real forms the single-diagram image assertion is equivalent
to quasi-distinction in the four ordinary types. -/
theorem labelCycle_range_iff (h : OrbitInput xs (root s)) :
    (∀ z : FormIndex xs s, Set.range (labelCycle h z.val) = singleCycleFibre xs s z.val) ↔
      quaternionic s = true ∨ Quasi xs (root s) := by
  cases hq : quaternionic s
  · rw [or_iff_right (by simp)]
    constructor
    · intro hf
      refine (quasi_iff_ordinary_fibres h hq).mpr ?_
      rintro z _ ⟨t,rfl⟩
      have he : Set.range (labelCycle h z) = singleCycleFibre xs s z :=
        hf ⟨z,form_of_label h t⟩
      have hm := Set.mem_range_self (f := labelCycle h z) t
      rw [he,labelCycle_ordinary h hq,singleCycleFibre,ite_eq_right (by simp [hq])] at hm
      obtain ⟨_,ha,hb⟩ := hm
      exact Sum.inl.inj hb ▸ ha
    · intro ht z
      have he : labelCycle h z.val = Sum.inl ∘ ordinaryCycle h hq z.val :=
        funext (labelCycle_ordinary h hq z.val)
      rw [he,Set.range_comp,(quasi_labels h hq ht z.val).2,singleCycleFibre,
        ite_eq_right (by simp [hq])]
  · exact ⟨fun _ ↦ .inl rfl,fun _ z ↦ labelCycle_range_star h hq z.val⟩

theorem CycleModel.range_eq {V : Type*} [Finite V] {h : OrbitInput xs (root s)}
    {f : Labels xs s z → V} {ac : V → CycleValue}
    (m : CycleModel h z f ac) (hi : UpperInput V xs s z) :
    Set.range ac = Set.range (labelCycle h z) := by
  have he : ac ∘ f = labelCycle h z := funext m.correct
  rw [← he,Set.range_comp,Set.range_eq_univ.mpr (thm_5_2 h hi m.realized).2,Set.image_univ]

theorem packet_range_iff {U : FormIndex xs s → Type*} [∀ z, Finite (U z)]
    {f : ∀ z : FormIndex xs s, Labels xs s z.val → U z}
    {ac : ∀ z : FormIndex xs s, U z → CycleValue}
    (h : OrbitInput xs (root s)) (hm : ∀ z, CycleModel h z.val (f z) (ac z))
    (hi : ∀ z, UpperInput (U z) xs s z.val) :
    (∀ z : FormIndex xs s, Set.range (ac z) = singleCycleFibre xs s z.val) ↔
      quaternionic s = true ∨ Quasi xs (root s) := by
  rw [← labelCycle_range_iff h]
  exact forall_congr' fun z ↦ by rw [(hm z).range_eq (hi z)]

end BMSZ.Construction
