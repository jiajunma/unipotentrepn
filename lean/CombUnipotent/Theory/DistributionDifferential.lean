import CombUnipotent.Theory.DistributionProject
import CombUnipotent.Theory.CentralAction

/-! # Differentiate an intertwiner across the outer automorphism -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen
namespace CharacterSpace
variable {S : Stage} {H : Type} [Group H] {X Y : Action H}
    {j : H →* S.G} {g : S.G} {f : H →* H}

/-- The differentiated action on a special-group representative.
Only curves in the subgroup and separating continuous functionals
are needed. -/
structure Differential (S : Stage) (j : H →* S.G) (X : Action H) where
  d : S.R →ₐ[ℂ] Module.End ℂ X.V
  dual : SeparatingDual ℂ X.V
  compat : ∀ (r : S.dirs.generators) (a : ℝ → H),
    (∀ u, j (a u) = S.dirs.curve r u) → ∀ (v : X.V) (l : X.V →L[ℂ] ℂ),
    HasDerivAt (fun u ↦ l (X.act (a u) v)) (l (d r v)) 0

namespace Differential
variable (x : Differential S j X) (y : Differential S j Y)
    (A : Annihilator.Adjoint S.dirs g)
    (lift : ∀ r, ∃ a : ℝ → H, ∀ u, j (a u) = S.dirs.curve r u)
    (conjugates : ∀ h, j (f h) = g * j h * g⁻¹)
    (m : Action.Match X (Langlands.pull f Y))

include lift conjugates

theorem generators (r : S.dirs.generators) (v : X.V) :
    m.f (x.d r v) = y.d (A.ad r) (m.f v) := by
  obtain ⟨a,ha⟩ := lift r
  let b : S.dirs.generators := ⟨A.ad r,A.preserves r⟩
  have hb (u : ℝ) : j (f (a u)) = S.dirs.curve b u := by
    rw [conjugates,ha,A.curve,mul_inv_cancel_right]
  let : SeparatingDual ℂ (Langlands.pull f Y).V := y.dual
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  have h := x.compat r a ha v (l.comp m.f)
  have he (u : ℝ) : m.f (X.act (a u) v) = Y.act (f (a u)) (m.f v) := m.intertwines _ _
  simp only [ContinuousLinearMap.comp_apply,he] at h
  exact h.unique (y.compat b _ hb _ l)

theorem intertwine (r : S.R) (v : X.V) :
    m.f (x.d r v) = y.d (A.ad r) (m.f v) := by
  have hr : r ∈ Algebra.adjoin ℂ S.dirs.generators := by rw [S.dirs.span]; trivial
  revert v
  refine Algebra.adjoin_induction
    (motive := fun r _ ↦ ∀ v, m.f (x.d r v) = y.d (A.ad r) (m.f v)) ?_ ?_ ?_ ?_ hr
  · exact fun a ha ↦ x.generators y A lift conjugates m ⟨a,ha⟩
  · intro c w
    rw [AlgEquiv.commutes]
    simp only [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,map_smul,map_one]
    rfl
  · intro a b _ _ ha hb w
    rw [map_add,map_add,map_add]
    exact (map_add m.f _ _).trans (congrArg₂ (· + ·) (ha w) (hb w))
  · intro a b _ _ ha hb w
    rw [map_mul,map_mul,map_mul]
    exact (ha _).trans (congrArg (y.d (A.ad a)) (hb w))

end Differential
end CharacterSpace

end BMSZ.Theory
