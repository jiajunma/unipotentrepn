import CombUnipotent.Construction.Recovery

/-! # The induction on rows in Theorem 5.2

The representation-theoretic inputs are separated into the relation of
Howe correspondence, the lift identity (3.16) and the associated cycle of
the lifts (Theorem 5.1). No injectivity of the parameter map is assumed.
-/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

/-- A denotes isomorphism classes. The two character actions are
bijections on the ambient set, not necessarily on a single packet. -/
structure Howe (A : Type*) where
  det : Kind → Signs → Fin 2 → A ≃ A
  negative : Kind → Signs → Fin 2 → A ≃ A
  trivial : ∀ s z, det s z 0 = Equiv.refl A
  theta : Kind → Signs → Signs → A → A → Prop
  unique : ∀ {s z u x y v}, theta s z u x v → theta s z u y v → x = y
  rep : ∀ {xs : DualPart}, Node xs → A
  step : ∀ {a xs} (p : Node (a :: xs)),
    theta p.kind p.sign p.source.sign
      (det p.source.kind p.source.sign p.pre (rep p.source))
      ((negative p.kind p.sign p.post).symm (rep p))
  ac : DualPart → Kind → Signs → A → ILS.MarkedCycle
  correct : ∀ {xs} (p : Node xs) (e : Fin 2), e.val < twists xs p.kind →
    ac xs p.kind p.sign (det p.kind p.sign e (rep p)) = p.cycle e

namespace Howe
variable {A : Type*} (m : Howe A) {xs : DualPart} {a : ℕ} {e f : Fin 2}

def twist (p : Node xs) (e : Fin 2) := m.det p.kind p.sign e (m.rep p)

theorem cycle (p : Node xs) : m.ac xs p.kind p.sign (m.rep p) = p.cycle 0 := by
  have h : (0 : Fin 2).val < twists xs p.kind := by unfold twists; split <;> decide
  simpa only [m.trivial,Equiv.refl_apply] using m.correct p 0 h

/-- The comparison of the two lifts takes place for the *same*
dual pair and the same two twists. -/
theorem descent {p q : Node (a :: xs)} (hk : p.kind = q.kind) (hz : p.sign = q.sign)
    (he : m.rep p = m.rep q) : p.source.sign = q.source.sign ∧ m.rep p.source = m.rep q.source := by
  have hc : p.cycle 0 = q.cycle 0 := by rw [← m.cycle,← m.cycle,hk,hz,he]
  obtain ⟨hs,hi,ho⟩ := Node.source_data hk hc
  have h := m.step p
  have hl : p.source.kind = q.source.kind := by rw [Node.source_kind,Node.source_kind,hk]
  rw [hk,hz,hs,hi,ho,hl,he] at h
  exact ⟨hs,(m.det _ _ _).injective (m.unique h (m.step q))⟩

theorem history {p q : Node xs} (hk : p.kind = q.kind) (hz : p.sign = q.sign)
    (he : m.rep p = m.rep q) : p.history = q.history := by
  induction xs with
  | nil => rw [Node.history,Node.history,← m.cycle,← m.cycle,hk,hz,he]
  | cons a xs ih =>
    obtain ⟨hs,hr⟩ := m.descent hk hz he
    rw [Node.history,Node.history,← m.cycle,← m.cycle,hk,hz,he,
      ih (show p.source.kind = q.source.kind by rw [Node.source_kind,Node.source_kind,hk]) hs hr]

/-- Injectivity for the ordinary types in Theorem 5.2. -/
theorem injective {p q : Node xs} (hk : p.kind = q.kind) (hz : p.sign = q.sign)
    (he : e.val < twists xs p.kind) (hf : f.val < twists xs q.kind)
    (hr : m.twist p e = m.twist q f) : p = q ∧ e = f := by
  have hc : p.cycle e = q.cycle f := by
    rw [← m.correct p e he,← m.correct q f hf]
    change m.ac xs p.kind p.sign (m.twist p e) = m.ac xs q.kind q.sign (m.twist q f)
    rw [hk,hz,hr]
  have heq := Node.determinant hk he hf hc
  unfold twist at hr
  rw [hk,hz,heq] at hr
  exact ⟨Node.history_injective hk hz (m.history hk hz ((m.det _ _ _).injective hr)),heq⟩

end Howe
end BMSZ.Construction
