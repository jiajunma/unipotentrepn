import CombUnipotent.MYD.MultiplicityIntegral

/-! # The four operations in the proof of Proposition 11.7

Truncation by an arbitrary marked pair need not descend. Nevertheless,
on surviving terms, adding back its absolute value recovers the entire
signed diagram. This suffices for multiplicity freeness.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical
variable {v : MarkedCycle} {z : ℤ × ℤ} {E F : ILS} {a : Signs} {x : MarkedPoint}

theorem apart_generator (h : point E.unmark ≠ point F.unmark) :
    Apart (generator E) (generator F) := by
  simpa [Apart,generator,forgetPoint_eq] using h

theorem MultiplicityFree.twist (hv : MultiplicityFree v) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    MultiplicityFree (linearTwist a b v) := by
  apply hv.map
  · intro X
    rw [twist_generator]
    exact generator _
  · intro X Y he
    rw [twist_generator,twist_generator]
    apply apart_generator
    rwa [unmark_twist X ha hb,unmark_twist Y ha hb]

theorem MultiplicityFree.character (hv : MultiplicityFree v) (j : ℤ) :
    MultiplicityFree (linearT j v) := by
  apply hv.map
  · intro X
    rw [T_generator]
    exact generator _
  · intro X Y he
    rw [T_generator,T_generator]
    apply apart_generator
    rwa [unmark_T,unmark_T]

theorem MultiplicityFree.augment (hv : MultiplicityFree v) (z : ℤ × ℤ) :
    MultiplicityFree (linearAugment z v) := by
  apply hv.map
  · intro X
    rw [Augment.linearAugment_generator]
    exact generator _
  · intro X Y he
    rw [Augment.linearAugment_generator,Augment.linearAugment_generator]
    apply apart_generator
    exact fun h ↦ he (point_tail h)

theorem MultiplicityFree.typed_augment (hv : MultiplicityFree v) (s : Kind) (z : ℤ × ℤ) :
    MultiplicityFree (Augment.marked s z v) := by
  rw [Augment.marked]
  split
  · exact hv.augment _
  · exact zero

theorem cut_abs (h : E.contains z) :
    absPair z ≤ hd E.unmark ∧ point (ILS.unmark (E.truncate z)) =
      point (remove E.unmark (absPair z)) := by
  cases E with
  | nil =>
    obtain rfl : z = (0,0) := h
    exact ⟨le_rfl,(remove_zero []).symm⟩
  | cons a E =>
    have hp : z.1.natAbs ≤ a.1.natAbs ∧
        (a.1 - z.1).natAbs = a.1.natAbs - z.1.natAbs := by
      have := h.1
      omega
    have hq : z.2.natAbs ≤ a.2.natAbs ∧
        (a.2 - z.2).natAbs = a.2.natAbs - z.2.natAbs := by
      have := h.2
      omega
    refine ⟨⟨hp.1,hq.1⟩,?_⟩
    simp only [ILS.truncate,unmark_cons,absPair,remove,hd_cons,List.tail_cons,hp.2,hq.2]
    rfl

theorem cut_recover (he : E.contains z) (hf : F.contains z)
    (h : point (ILS.unmark (E.truncate z)) = point (ILS.unmark (F.truncate z))) :
    point E.unmark = point F.unmark := by
  obtain ⟨⟨h₁,h₂⟩,hu⟩ := cut_abs he
  obtain ⟨⟨h₃,h₄⟩,hv⟩ := cut_abs hf
  rw [hu,hv] at h
  have heq := point_head h
  simp only [remove,hd_cons,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at heq
  have hx : hd E.unmark = hd F.unmark := by ext <;> omega
  rw [← point_pad E.unmark,← point_pad F.unmark,hx]
  exact point_cons (point_tail h) _

theorem MultiplicityFree.truncate (hv : MultiplicityFree v) (z : ℤ × ℤ) :
    MultiplicityFree (linearTruncate z v) := by
  apply hv.map
  · intro X
    rw [truncate_generator]
    split
    · exact generator _
    · exact zero
  · intro X Y he
    rw [truncate_generator,truncate_generator]
    split_ifs with hx hy
    · apply apart_generator
      exact fun h ↦ he (cut_recover hx hy h)
    all_goals simp [Apart]

end BMSZ.Orbit.MYD
