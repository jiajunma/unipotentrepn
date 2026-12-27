import CombUnipotent.Fock.DualPair

/-! # The zero-space seed and a nonzero fixed vector at the first lift -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

variable {G H K : Type} [Group G] [Group H] [Group K]
  {X T : Action (G × H)} {Y R : Action (H × K)}
  {P D : Action H} {S : Action K} {Z : Action G}

/-- The two scalar coefficients transform by opposite characters of the
zero-dimensional group. This allows either the trivial or the genuine seed. -/
structure Cancel (X : Action (G × H)) (P : Action H) where
  left : X.V →L[ℂ] ℂ
  right : P.V →L[ℂ] ℂ
  lne : ∃ x, left x ≠ 0
  rne : ∃ y, right y ≠ 0
  invariant : ∀ h x y, left (X.act (1,h) x) * right (P.act h y) = left x * right y

theorem Cancel.nonzero (E : Cancel X P) (D : Tensor X P T)
    (hu : D.Extends) (hq : T.Coinvariants Z) : Nontrivial Z.V := by
  let f : X.V →ₗ[ℂ] P.V →ₗ[ℂ] ℂ := E.left.toLinearMap.smulRight E.right.toLinearMap
  obtain ⟨x,hx⟩ := E.lne
  obtain ⟨y,hy⟩ := E.rne
  exact D.nonzero hu hq (f := f)
    ((E.left.continuous.comp continuous_fst).mul (E.right.continuous.comp continuous_snd))
    E.invariant (x := x) (y := y) (mul_ne_zero hx hy)

/-- At the first step the larger group acts trivially on the oscillator
for the zero space. Its action on the whole quotient is then trivial. -/
theorem Tensor.fixed (D : Tensor X P T) (hq : T.Coinvariants Z)
    (hx : ∀ g x, X.act (g,1) x = x) (g z) : Z.act g z = z := by
  obtain ⟨q,hs,_,_,he⟩ := hq
  obtain ⟨w,rfl⟩ := hs z
  let A : T.V →L[ℂ] T.V := ⟨T.act (g,1),T.cont (g,1)⟩
  have ha : q.comp A = q := by
    apply ContinuousLinearMap.ext_on D.total
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change q (T.act (g,1) (D.pure x y)) = q (D.pure x y)
    rw [← D.action,hx,map_one,one_apply_eq_self]
  rw [← he]
  exact DFunLike.congr_fun ha w

theorem DualPair.fixed_functional (E : DualPair P D) (hn : Nontrivial P.V)
    (hp : ∀ h p, P.act h p = p) :
    ∃ f : D.V →L[ℂ] ℂ, (∃ d, f d ≠ 0) ∧ ∀ h d, f (D.act h d) = f d := by
  obtain ⟨p,hp'⟩ := exists_ne (0 : P.V)
  refine ⟨⟨E.eval p,E.cont.comp (continuous_const.prodMk continuous_id)⟩,
    E.detects p hp',fun h d ↦ ?_⟩
  change E.eval p (D.act h d) = E.eval p d
  simpa only [hp] using E.invariant h p d

end BMSZ.UnitaryFock
