import CombUnipotent.Fock.Functional

/-! # A single dual in the upper lift and a quotient of the oscillator -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

variable {G H K : Type} [Group G] [Group H] [Group K]
  {X T : Action (G × H)} {Y R : Action (H × K)}
  {P D : Action H} {S : Action K} {Z : Action G}

/-- Only the separating direction of the smooth contragredient is used. -/
structure DualPair (P D : Action H) where
  eval : P.V →ₗ[ℂ] D.V →ₗ[ℂ] ℂ
  cont : Continuous fun p : P.V × D.V ↦ eval p.1 p.2
  invariant : ∀ h p d, eval (P.act h p) (D.act h d) = eval p d
  detects : ∀ p, p ≠ 0 → ∃ d, eval p d ≠ 0

/-- A quotient after restriction of both oscillators to the common group. -/
structure RestrictQuotient (X : Action (G × H)) (Y : Action (H × K)) where
  q : X.V →L[ℂ] Y.V
  equiv : ∀ h x, q (X.act (1,h) x) = Y.act (h,1) (q x)
  onto : Function.Surjective q

theorem RestrictQuotient.survival (B : RestrictQuotient X Y) (E : DualPair P D)
    (U : Tensor X D T) (hu : U.Extends) (upper : T.Coinvariants Z)
    (L : Tensor Y S R) (lower : R.Coinvariants P) (hn : Nontrivial P.V) :
    Nontrivial Z.V := by
  obtain ⟨r,hr,_,_,he⟩ := lower
  obtain ⟨y,z,hz⟩ := L.some_survives hr hn
  obtain ⟨x,rfl⟩ := B.onto y
  obtain ⟨d,hd⟩ := E.detects _ hz
  let A := r.toLinearMap.comp ((L.pure.flip z).comp B.q.toLinearMap)
  let f := E.eval.comp A
  refine U.nonzero hu upper (f := f) ?_ ?_ (x := x) (y := d) hd
  · exact E.cont.comp ((r.continuous.comp
      (L.cont.comp ((B.q.continuous.comp continuous_fst).prodMk continuous_const))).prodMk
        continuous_snd)
  · intro h v w
    change E.eval (r (L.pure (B.q (X.act (1,h) v)) z)) (D.act h w) =
      E.eval (r (L.pure (B.q v) z)) w
    have hl := L.action h 1 (B.q v) z
    rw [map_one,one_apply_eq_self] at hl
    rw [B.equiv,hl,he,E.invariant]

end BMSZ.UnitaryFock
