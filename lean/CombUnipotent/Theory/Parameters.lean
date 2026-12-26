import CombUnipotent.LocalAssumptions
import CombUnipotent.Construction.Exhaustion

/-! # Applying the local theorems to Construction (3.16) and Theorem 5.2 -/

namespace BMSZ.Theory
open Analysis (Kind)
open Construction DualPart Orbit Counting

/-- The ordinary recursion. No uniqueness in a correspondence, nonvanishing
of the representations or identity of associated cycles is required here. -/
structure Recursion (T : Tower) where
  det : Kind → Signs → Fin 2 → T.A ≃ T.A
  negative : Kind → Signs → Fin 2 → T.A ≃ T.A
  trivial : ∀ s z, det s z 0 = Equiv.refl T.A
  det_irr : ∀ {s z x}, T.Irr s z x → ∀ e, T.Irr s z (det s z e x)
  negative_irr : ∀ {s z x}, T.Irr s z x → ∀ e, T.Irr s z ((negative s z e).symm x)
  rep : ∀ {xs : DualPart}, Node xs → T.A
  pairs : ∀ {a xs} (p : Node (a :: xs)), T.pair p.kind p.sign p.source.sign
  eq_3_16 : ∀ {a xs} (p : Node (a :: xs)),
    rep p = negative p.kind p.sign p.post
      (T.lift p.kind p.sign p.source.sign
        (det p.source.kind p.source.sign p.pre (rep p.source)))

namespace Recursion
variable {D : LocalData} [LocalAssumptions D] {T : Tower} (r : Recursion T)
  {xs : DualPart} {s : Kind}

/-- The two representation-theoretic conclusions needed from Theorem 5.1.
They are deliberately separate from the statement of Howe duality. -/
structure Cycles (ac : DualPart → Kind → Signs → T.A → ILS.MarkedCycle) : Prop where
  irr : ∀ {ys} (p : Node ys), T.Irr p.kind p.sign (r.rep p)
  cycle : ∀ {ys} (p : Node ys) (e : Fin 2), e.val < twists ys p.kind →
    ac ys p.kind p.sign (r.det p.kind p.sign e (r.rep p)) = p.cycle e

variable {ac : DualPart → Kind → Signs → T.A → ILS.MarkedCycle}

theorem graph (h : r.Cycles ac) {a : ℕ} (p : Node (a :: xs)) :
    T.Corresponds p.kind p.sign p.source.sign
      (r.det p.source.kind p.source.sign p.pre (r.rep p.source))
      ((r.negative p.kind p.sign p.post).symm (r.rep p)) := by
  refine ⟨r.pairs p,?_,r.negative_irr (h.irr p) _,?_⟩
  · rw [← p.source_kind]
    exact r.det_irr (h.irr p.source) _
  · rw [r.eq_3_16 p, Equiv.symm_apply_apply]
    exact Action.quotient_self _

/-- Supply the one use of Howe duality in the descent argument. -/
def comparison (hT : T ∈ D.towers) (h : r.Cycles ac) : Howe T.A where
  det := r.det
  negative := r.negative
  trivial := r.trivial
  theta := T.Corresponds
  unique := (Tower.howeDuality hT).source
  rep := r.rep
  step := r.graph h
  ac := ac
  correct := h.cycle

/-- The actual det-twisted labels, defined without any external theorem. -/
def parameter (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs)
    (t : Labels xs s z) : T.A :=
  let p := (nodeEquiv h hr z t.1).val
  r.det p.kind p.sign (t.2.castLE (twists_le xs s)) (r.rep p)

theorem injective (hT : T ∈ D.towers) (hc : r.Cycles ac)
    (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    Function.Injective (r.parameter h hr z) :=
  (r.comparison hT hc).ordinary_injective h hr z

end Recursion
end BMSZ.Theory
