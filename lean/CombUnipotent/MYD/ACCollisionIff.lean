import CombUnipotent.MYD.ACCollision
import CombUnipotent.MYD.ACInjectionLabels

/-! # Exact row criteria for injectivity of the full marked cycle

The ordinary label set has a single twist for empty D. The unrestricted
two-element determinant factor of (11.22) needs a separate nonempty hypothesis.
-/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {b : Bool} {γ : RootType}

/-- The redundant determinant at empty D fixes the empty marked diagram. -/
theorem bdCycle_empty_D : ¬Function.Injective (bdCycle [] false) := by
  let a : BDExt [] false := ⟨(emptyD,∅),emptyD_mem,
    Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have he : emptyD.cycle ∅ = [(1,[])] := emptyD.cycle_empty _ (emptyD.depth_zero.mpr ⟨rfl,rfl⟩)
  have hu : bdCycle [] false (a,0) = bdCycle [] false (a,1) := by
    change ACResult.realize ((emptyD.cycle ∅).pre 0) =
      ACResult.realize ((emptyD.cycle ∅).pre 1)
    rw [he]
    rfl
  intro hi
  exact zero_ne_one (congrArg Prod.snd (hi hu))

theorem bdCycle_injective_iff (h : OrbitInput dp (bdLabel b)) :
    Function.Injective (bdCycle dp b) ↔ (b = true ∨ dp ≠ []) ∧ PairGap dp (bdLabel b) := by
  refine ⟨fun hi ↦ ⟨?_,bd_injective_pairGap h hi⟩,fun ⟨hn,hg⟩ ↦ bdCycle_injective h hn hg⟩
  cases b
  · exact .inr (by rintro rfl; exact bdCycle_empty_D hi)
  · exact .inl rfl

theorem cmCycle_injective_iff (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M) :
    Function.Injective (cmCycle dp γ) ↔ PairGap dp.tail (bdLabel (decide (γ = .M))) :=
  ⟨cm_injective_pairGap h hm,cmCycle_injective h hm⟩

end DualPart

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {γ : RootType} {τ σ : PBP}

private theorem node_collision (h : OrbitInput xs γ) (hn : ¬ACGap xs γ) :
    ∃ p q : Node xs, p.kind = ordinary γ ∧ q.kind = ordinary γ ∧ p.sign = q.sign ∧
      p ≠ q ∧ p.t.cycle p.w = q.t.cycle q.w := by
  by_cases hm : γ = .C ∨ γ = .M
  · rw [acGap_cm xs hm] at hn
    cases xs with
    | nil => exact (hn (by intro j; simp [row,h.regular])).elim
    | cons x xs =>
      have hh := h.tail
      rw [cm_bd_eq hm] at hh
      obtain ⟨_,_,c⟩ := ACCollision.of_not_gap hh hn
      obtain ⟨τ,σ,ht,hs,hne,hz,he⟩ := c.cm h hm
      have ha := ((mem_extended _ _ _ _).mp ht).2.1
      have hb := ((mem_extended _ _ _ _).mp hs).2.1
      exact ⟨⟨τ,∅,ha.symm ▸ h,by rwa [ha]⟩,⟨σ,∅,hb.symm ▸ h,by rwa [hb]⟩,
        congrArg ordinary ha,congrArg ordinary hb,hz,fun e ↦ hne (congrArg Node.t e),he⟩
  · obtain ⟨b,hb⟩ : ∃ b, ordinary γ = ordinary (bdLabel b) := by
      cases γ <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩ | simp at hm
    rw [ACGap,ite_eq_right hm] at hn
    have hg : ¬PairGap xs (bdLabel b) := fun hg ↦ hn (hg.of_ordinary hb.symm)
    obtain ⟨τ,σ,c⟩ := ACCollision.of_not_gap (h.of_ordinary hb) hg
    have ht := c.left.type.trans hb.symm
    have hs := c.right.type.trans hb.symm
    exact ⟨⟨τ,∅,h.of_ordinary ht.symm,c.left.mem⟩,⟨σ,∅,h.of_ordinary hs.symm,c.right.mem⟩,
      ht,hs,c.signature,fun e ↦ c.distinct (congrArg Node.t e),c.cycle⟩

/-- A failed row comparison gives a collision within a single signature. -/
theorem ordinaryCycle_collision (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hn : ¬ACGap xs (root s)) :
    ∃ (z : Signs) (a b : Labels xs s z), a ≠ b ∧ ordinaryCycle h hr z a = ordinaryCycle h hr z b := by
  obtain ⟨p,q,hp,hq,hz,hne,hc⟩ := node_collision h hn
  let a : AtKind xs s p.sign := ⟨p,hp.trans (root_ordinary hr),rfl⟩
  let b : AtKind xs s p.sign := ⟨q,hq.trans (root_ordinary hr),hz.symm⟩
  let e : Fin (twists xs s) := ⟨0,by unfold twists; split <;> decide⟩
  let f := nodeEquiv h hr p.sign
  refine ⟨p.sign,(f.symm a,e),(f.symm b,e),?_,?_⟩
  · intro eq
    exact hne (congrArg Subtype.val (f.symm.injective (congrArg Prod.fst eq)))
  · simp only [ordinaryCycle,f,Equiv.apply_symm_apply,a,b,Node.cycle,hc]

/-- A criterion uniform over ordered signatures. -/
theorem ordinaryCycle_injective_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false) :
    (∀ z, Function.Injective (ordinaryCycle h hr z)) ↔ ACGap xs (root s) := by
  refine ⟨?_,ordinaryCycle_injective h hr⟩
  intro hi
  by_contra hn
  obtain ⟨z,_,_,hne,he⟩ := ordinaryCycle_collision h hr hn
  exact hne (hi z he)

theorem ordinaryCycle_injective_iff_rows (h : OrbitInput xs (root s))
    (hr : quaternionic s = false) :
    (∀ z, Function.Injective (ordinaryCycle h hr z)) ↔
      ∀ j, row xs (acStart (root s) j) = row xs (acStart (root s) j + 3) →
        row xs (acStart (root s) j) = 0 :=
  (ordinaryCycle_injective_iff h hr).trans (acGap_iff_rows h)

end BMSZ.Construction
