import CombUnipotent.Construction.Exhaustion
import CombUnipotent.MYD.FixedForm

/-! # Theorem 5.3(a), including all determinant translates -/

namespace ACResult

theorem IsMultiplicityFree.pre {L : ACResult} (h : L.IsMultiplicityFree) (e : Fin 2) :
    IsMultiplicityFree (L.pre e) := by
  have hu (E : ILS) : (ILS.innerPreTwist E e).unmark = E.unmark := by
    fin_cases e
    · rfl
    · exact ILS.unmark_twist E (.inr rfl) (.inr rfl)
  refine ⟨UnitCoeffs.pre h.1 e,?_⟩
  have hs (E : ILS) : (ILS.innerPreTwist E e).signedRows = E.signedRows := by
    funext i; rw [ILS.signedRows,hu]; rfl
  simp only [ACResult.pre,List.pairwise_map,hs]
  exact h.2

end ACResult

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Orbit.SYD Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {γ : RootType}

/-- A nonzero sum of admissible marked diagrams over distinct signed diagrams.
The marks are retained when computing the coefficient. -/
def SimpleSupport (xs : DualPart) (γ : RootType) (z : Signs) (L : ILS.MarkedCycle) : Prop :=
  L ≠ 0 ∧ Set.InjOn ILS.MarkedPoint.forget (↑L.support : Set ILS.MarkedPoint) ∧
  ∀ x ∈ L.support, L x = 1 ∧ ∃ E, IsDiagram xs γ E ∧ E.sign = intPair z ∧ E.marked = x

theorem Node.support (p : Node xs) {e : Fin 2} (he : e.val < twists xs p.kind)
    (hk : p.kind = ordinary γ) : SimpleSupport xs γ p.sign (p.cycle e) := by
  have ha := (p.t.cycle_multiplicity p.w).pre e
  have hn := (cycle_nonzero p.valid p.mem).1
  refine ⟨(ACResult.realize_ne_zero ha.1).mpr (by simpa only
    [ACResult.pre,ne_eq,List.map_eq_nil_iff] using hn),ACResult.support_inj ha,?_⟩
  intro x hx
  obtain ⟨r,hr,hx'⟩ := (ACResult.mem_realize ha.1 x).mp hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  refine ⟨ACResult.realize_one ha x hx,ILS.innerPreTwist t.2 e,?_,?_,hx'⟩
  · apply IsDiagram.of_ordinary _ hk
    have hd := cycle_diagram p.valid p.mem ht
    by_cases h : twists xs p.kind = 1
    · have : e = 0 := by omega
      subst e
      exact hd
    · exact hd.det (p.bd_of_double h).orthogonal e
  · rw [ILS.innerPreTwist_sign]
    exact (p.t.cycle_valid_sign p.w t ht).2

theorem root_ordinary (hr : quaternionic s = false) : ordinary (root s) = s := by
  cases s <;> first | rfl | contradiction

noncomputable def ordinaryCycle (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (t : Labels xs s z) :=
  (nodeEquiv h hr z t.1).val.cycle (t.2.castLE (twists_le xs s))

theorem simple (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (t : Labels xs s z) :
    SimpleSupport xs (root s) z (ordinaryCycle h hr z t) := by
  let p := nodeEquiv h hr z t.1
  have hb : (t.2.castLE (twists_le xs s)).val < twists xs p.val.kind := by
    rw [p.property.1]; exact t.2.isLt
  have hs := p.val.support hb (p.property.1.trans (root_ordinary hr).symm)
  rw [p.property.2] at hs
  exact hs

namespace Howe
variable {U : Type*} {A : Type} (m : Howe A)

theorem ac_eq (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (t : Labels xs s z) :
    m.ac xs s z (m.ordinaryMap h hr z t) = ordinaryCycle h hr z t := by
  let p := nodeEquiv h hr z t.1
  have hb : (t.2.castLE (twists_le xs s)).val < twists xs p.val.kind := by
    rw [p.property.1]; exact t.2.isLt
  have hc := m.correct p.val _ hb
  change m.ac xs p.val.kind p.val.sign (m.twist p.val _) = _ at hc
  rw [p.property.1,p.property.2] at hc
  exact hc

theorem thm_5_3_a [Finite U] (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hi : UpperInput U xs s z) (f : Labels xs s z → U) (incl : U → A)
    (hm : ∀ t, incl (f t) = m.ordinaryMap h hr z t) (u : U) :
    SimpleSupport xs (root s) z (m.ac xs s z (incl u)) := by
  have hb := thm_5_2 h hi (f := f) (Or.inl ⟨hr,A,m,incl,hm⟩)
  obtain ⟨t,rfl⟩ := hb.2 u
  rw [hm,m.ac_eq h hr t]
  exact simple h hr t

end Howe
end BMSZ.Construction
