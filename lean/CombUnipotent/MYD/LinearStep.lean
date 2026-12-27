import CombUnipotent.MYD.MarkedLift

/-! # The linear recursion in (11.2)

Weights and signs in the intermediate sums are unrestricted. In particular
the input can have cancellations and several choices of list representatives.
-/

namespace ACResult
open ILS

/-- Extension of a row operation that takes each basis vector to one basis vector. -/
theorem realize_row_operation (f : ILS → ILS) (hf : ∀ E : ILS, f E.pad = (f E).pad)
    (L : ACResult) :
    realize (L.map fun r ↦ (r.1, f r.2)) = linear (fun E ↦ [f E]) L.realize := by
  have h : (L.map fun r ↦ (r.1, f r.2)) = onTerms (fun E ↦ [f E]) L := by
    induction L with
    | nil => rfl
    | cons r L ih => simp [onTerms] at ih ⊢; exact ih
  rw [h]
  exact realize_terms (op := fun E ↦ [f E]) (fun E ↦ by rw [hf]; rfl) L

/-- The sign twist of (9.17) extended to integral cycles. -/
noncomputable def linearTwist (a b : ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  linear fun E ↦ [E.twistBD a b]

theorem realize_twist (L : ACResult) (a b : ℤ) :
    (L.twistBD a b).realize = linearTwist a b L.realize := by
  exact realize_row_operation (fun E ↦ E.twistBD a b) (fun E ↦ E.twistBD_pad a b) L

/-- The four lifts (9.31)–(9.32) with the adjusted metaplectic marking. -/
noncomputable def linearTheta (γ : RootType) (p q : ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  linear fun E ↦ E.thetaLift γ p q

theorem realize_theta (L : ACResult) (γ : RootType) (p q : ℤ) :
    (L.thetaLift γ p q).realize = linearTheta γ p q L.realize :=
  realize_terms (op := fun E ↦ E.thetaLift γ p q) (fun E ↦ E.thetaLift_pad γ p q) L

end ACResult

namespace AC
open ILS ACResult

/-- One application of (11.2) as a linear map, in the order of the paper. -/
noncomputable def linearStep (γ : RootType) (p q : ℤ) (e w : Fin 2) :
    MarkedCycle →ₗ[ℤ] MarkedCycle :=
  let before := if (γ = .C ∨ γ = .M) ∧ w = 1 then linearTwist (-1) (-1) else LinearMap.id
  let after := if (γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) ∧ e = 1 then
      linearTwist 1 (-1) else LinearMap.id
  after.comp ((linearTheta γ p q).comp before)

theorem realize_step (L : ACResult) (γ : RootType) (p q : ℤ) (e w : Fin 2) :
    (step L γ p q e w).realize = linearStep γ p q e w L.realize := by
  simp only [step, linearStep, LinearMap.comp_apply, ← ite_and]
  split_ifs <;> simp only [realize_twist, realize_theta, LinearMap.id_apply]

theorem step_congr {L R : ACResult} (he : L.realize = R.realize)
    (γ : RootType) (p q : ℤ) (e w : Fin 2) :
    (step L γ p q e w).realize = (step R γ p q e w).realize := by
  rw [realize_step, realize_step, he]

/-- Composition for a chain written from the innermost step out. -/
noncomputable def linearChain : List ACStepData → (MarkedCycle →ₗ[ℤ] MarkedCycle)
  | [] => LinearMap.id
  | s :: ss => (linearChain ss).comp (linearStep s.γ s.p s.q s.ε_τ s.ε_wp)

theorem realize_chain (L : ACResult) (ss : List ACStepData) :
    ACResult.realize (ss.foldl (fun A s ↦ step A s.γ s.p s.q s.ε_τ s.ε_wp) L) =
      linearChain ss L.realize := by
  induction ss generalizing L with
  | nil => rfl
  | cons s ss ih => rw [List.foldl_cons, ih, realize_step, linearChain, LinearMap.comp_apply]

theorem realize_fold (γ : RootType) (ss : List ACStepData) :
    (fold γ ss).realize = linearChain ss (base γ).realize :=
  realize_chain _ _

end AC
