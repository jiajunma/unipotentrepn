import CombUnipotent.Theory.JAMSNormalProduct

/-! # The two contractions for the unitary Hom action -/

namespace BMSZ.AC.TypeA
open scoped Classical
open Finset
set_option maxHeartbeats 600000

/-- Identify the spectator index of two row operators. -/
theorem pair_collapse {A ι κ : Type} [AddCommMonoid A] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (j k : ι) (u : κ → κ → A) :
  (∑ a, ∑ b, if (j,a) = (k,b) then u a b else 0) =
        if j = k then ∑ a, u a a else 0 := by
  by_cases h : j = k
  · subst k
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq, h]

/-- Cancellation of the row and column contractions. -/
theorem cross_collapse {A ι κ : Type} [Ring A] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (z d : ι × κ → A)
    (i j : ι) (a b : κ) :
  (∑ c : κ, ∑ s : ι,
        ((if (j,c) = (s,b) then z (i,c) * d (s,a) else 0) -
         (if (s,a) = (i,c) then z (s,b) * d (j,c) else 0))) = 0 := by
  classical
  simp [Finset.sum_sub_distrib, Prod.mk.injEq, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq']

end BMSZ.AC.TypeA
