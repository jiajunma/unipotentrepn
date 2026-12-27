import CombUnipotent.MYD.FixedACReport
import CombUnipotent.MYD.ACUniformPacket

/-! # The fixed-signature test on the construction and its image -/

namespace BMSZ.Construction.FixedAC
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {V : Type*}

/-- The enumeration has the size predicted by the full-group count. -/
theorem length_labels (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    (labels h hr z).length = twists xs s * goodCount xs s z := by
  have hb : Function.Bijective (labels h hr z).get := by
    refine ⟨List.nodup_iff_injective_get.mp (nodup_labels h hr z),?_⟩
    intro a
    obtain ⟨i,hi,ha⟩ := List.getElem_of_mem (mem_labels h hr a)
    exact ⟨⟨i,hi⟩,ha⟩
  rw [← card_labels h z,← Nat.card_congr (Equiv.ofBijective _ hb),Nat.card_fin]

theorem run_small (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hz : twists xs s * goodCount xs s z ≤ 1) : run xs s z = .injective := by
  rw [run_injective_iff h hr]
  intro a b _
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (mem_labels h hr a)
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem (mem_labels h hr b)
  rw [(nodup_labels h hr z).getElem_inj_iff]
  rw [← length_labels h hr z] at hz
  omega

theorem run_nonform (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hz : ¬Form xs s z) : run xs s z = .injective := by
  rw [run_injective_iff h hr]
  intro a
  exact (hz (form_of_label h a)).elim

theorem run_iff_labelCycle (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) : run xs s z = .injective ↔ Function.Injective (labelCycle h z) := by
  rw [run_injective_iff h hr]
  simp only [Function.Injective,labelCycle_ordinary h hr,Sum.inl.injEq]

theorem run_all_forms_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false) :
    (∀ z : FormIndex xs s, run xs s z.val = .injective) ↔ ACGap xs (root s) := by
  simp only [run_iff_labelCycle h hr,labelCycle_forms_iff h,CycleCriterion,hr,
    Bool.false_eq_true,false_or]

section
variable {h : OrbitInput xs (root s)} {f : Labels xs s z → V} {ac : V → CycleValue}

theorem run_iff_image (hr : quaternionic s = false) (m : CycleModel h z f ac) :
    run xs s z = .injective ↔ Set.InjOn ac (Set.range f) :=
  (run_iff_labelCycle h hr z).trans m.injOn_iff.symm

theorem run_iff_packet [Finite V] (hr : quaternionic s = false) (m : CycleModel h z f ac)
    (hi : UpperInput V xs s z) :
    run xs s z = .injective ↔ Function.Injective ac :=
  (run_iff_labelCycle h hr z).trans (m.injective_iff hi).symm

/-- Negative certificates yield a pair in the constructed image without any
exhaustion or upper bound. -/
theorem run_collision_image (hr : quaternionic s = false) (m : CycleModel h z f ac)
    {A B : Parameter} {L : ACResult} (he : run xs s z = .collision A B L) :
    ∃ a b : Labels xs s z, describe h hr a = A ∧ describe h hr b = B ∧
      f a ≠ f b ∧ ac (f a) = .inl L.realize ∧ ac (f b) = .inl L.realize := by
  obtain ⟨_,a,b,hne,ha,hb,hu,hv⟩ := run_collision h hr he
  refine ⟨a,b,ha,hb,fun eq ↦ hne (m.realized.injective eq),?_⟩
  rw [m.correct,m.correct,labelCycle_ordinary h hr,labelCycle_ordinary h hr,hu,hv]
  exact ⟨rfl,rfl⟩

end

end BMSZ.Construction.FixedAC
