import CombUnipotent.Cartans.RealParameterDoubleRows

/-! # The one-sided comparison (4.17) on a Harish-Chandra cell -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation JInduction Relation
variable {G H W J C : Type} [Group G] [Group H] [AddCommGroup W] [Module ℂ W]
  {r : J → H × G} {π : Representation ℂ (H × G) W} {I : C → Type}
  {Q : C → FDRep ℂ (H × G)} {c : Basis (Σ z, I z) ℂ W}
  {d : ∀ z, Basis (I z) ℂ (Q z).V}


variable [Finite G] {N Ω : Type} [Fintype N] [PartialOrder Ω]
  {S : Resolution G N} {special : N → Prop} {family : N → Ω}

/-- The highest weight double cells. The support condition is imposed
individually on double cell subquotients as in Proposition 3.22(c). -/
structure DoubleOrder (S : Resolution G N) (special : N → Prop) (family : N → Ω)
    (r : J → H × G) (π : Representation ℂ (H × G) W) (Q : C → FDRep ℂ (H × G))
    (c : Basis (Σ z, I z) ℂ W) (d : ∀ z, Basis (I z) ℂ (Q z).V) where
  rows : Grouped r π Q c d
  generates : Subgroup.closure (Set.range r) = ⊤
  label : C → N
  distinguished (z : C) : special (label z)
  covers (z : C) (n : N) : S.mult (realize (Grouped.onRight Q z)) n ≠ 0 →
    family (label z) = family n
  order (k l : Σ z, I z) : reach π c k l → family (label k.1) ≤ family (label l.1)

namespace DoubleOrder

variable (D : DoubleOrder S special family r π Q c d) [Finite H] [FiniteDimensional ℂ W]
  [Fintype C] [∀ z, Fintype (I z)]

theorem highest_bound (k : Σ z, I z) (n : N)
    (hn : S.mult (highest (lhs π) (rhs π) c k) n ≠ 0) :
    family (D.label k.1) ≤ family n := by
  obtain ⟨z,hz,he⟩ := D.rows.occurs D.generates S hn
  rw [← D.covers z n he]
  exact D.order k (D.rows.vertex z) hz

variable {R L V U T E F : Type} [Ring R] [Algebra ℂ R] [AddCommGroup L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {A : RealTorus.Coherent.Coset G L} {s : T → G} {ρ : Representation ℂ G V}
  {δ : Representation ℂ G U} {a : E → Σ z, I z} {b : Basis E ℂ V} {u : Basis F ℂ U}
  (B : Comparison R A s ρ (lhs π) (rhs π) a b c) (M : Slice s ρ δ b u)

include B in
theorem formula_4_17 (n : N) (h : S.mult δ n ≠ 0) :
    family (D.label (a (M.embedding M.origin)).1) ≤ family n := by
  let k := a (M.embedding M.origin)
  let Z : Subquotient (B.real k) δ :=
    M.subquotient B.walls.generates (B.stable k) (show both (lhs π) (rhs π) c k k from .refl)
  exact D.highest_bound k n (B.to_highest S Z h)

end DoubleOrder

end BMSZ.Counting.Continuation.Wall
