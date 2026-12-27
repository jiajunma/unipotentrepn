import CombUnipotent.Analysis.StarExact
import CombUnipotent.Analysis.CutoffForm
import CombUnipotent.Analysis.OpenCellSmoothing

/-!
# The test-to-full map and mixed pairing in the proof of Theorem 7.5
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory

variable {E F U V : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The two implications are exactly the extensions of (7.18).
In this situation both maps go from test to full, in contrast with the
contravariant second map used for a principal-series inclusion. -/
structure Tests (A : Pairing E F) (B : Pairing U V) (i : E →ₗ[ℂ] U) (j : F →ₗ[ℂ] V) : Prop where
  agrees : ∀ x y, B (i x) (j y) = A x y
  left : ∀ u, (∀ y, B u (j y) = 0) → ∀ v, B u v = 0
  right : ∀ v, (∀ x, B (i x) v = 0) → ∀ u, B u v = 0

variable {A : Pairing E F} {B : Pairing U V} {i : E →ₗ[ℂ] U} {j : F →ₗ[ℂ] V}

section Cutoff
open Cutoff
variable {G K P Q : Type*} [MeasurableSpace K] [MeasurableSpace G]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  {dg : Measure G} {dk : Measure K} [TopologicalSpace K] {Ω : Set K}
  {C : CompactModel dk G P Q} {η : Exhaustion Ω}
  {X X₀ : Submodule ℂ (K → P)} {Y Y₀ : Submodule ℂ (K → Q)}
  {n m : ℕ} {s : Kind} {N M χ μ : ℝ} [CompactSpace K] [SFinite dk]

theorem from_cutoffs (D : Cutoff.Radial dg dk s N M χ μ n m C.U C.ρ)
    (hμ : 2*|χ| - M/2 - s.mult < μ) (R : Realized C η X X₀ Y Y₀)
    (x : U → K → P) (y : V → K → Q)
    (hx : ∀ u, x u ∈ X) (hy : ∀ v, y v ∈ Y)
    (hx₀ : ∀ t ∈ X₀, ∃ e, x (i e) = t) (hy₀ : ∀ t ∈ Y₀, ∃ f, y (j f) = t)
    (ha : ∀ e f, A e f = C.pair dg (x (i e)) (y (j f)))
    (hb : ∀ u v, B u v = C.pair dg (x u) (y v)) : Tests A B i j := by
  refine ⟨fun e f ↦ (hb _ _).trans (ha e f).symm,?_,?_⟩
  · intro u h v
    rw [hb]
    refine (lemma_7_7 D hμ R (hx u)).mp ?_ _ (hy v)
    intro t ht
    obtain ⟨f,rfl⟩ := hy₀ t ht
    exact (hb u _).symm.trans (h f)
  · intro v h u
    rw [hb]
    refine (lemma_7_7_dual D hμ R (hy v)).mp ?_ _ (hx u)
    intro t ht
    obtain ⟨e,rfl⟩ := hx₀ t ht
    exact (hb _ v).symm.trans (h e)

end Cutoff

namespace Tests
variable (d : Tests A B i j)
include d

theorem flip : Tests A.flip B.flip j i :=
  ⟨fun y x ↦ d.agrees x y,d.right,d.left⟩

theorem carries : Carries A B i := by
  intro x hx
  exact (mem_radical B _).mpr (d.left _ (fun y ↦ (d.agrees x y).trans
    ((mem_radical A _).mp hx _)))

theorem injective : Function.Injective d.carries.map := by
  apply d.carries.map_injective_iff.mpr
  refine le_antisymm (fun x hx ↦ ?_) d.carries
  exact (mem_radical A _).mpr fun y ↦ (d.agrees x y).symm.trans ((mem_radical B _).mp hx _)

/-- The first argument is in the full quotient, the second is in the
contragredient test quotient. -/
def mixed : Pairing (Star B) (Star A.flip) :=
  ((Pairing.reduce B).flip.comp d.flip.carries.map).flip

theorem mixed_mk (u y) :
    d.mixed (B.ker.mkQ u) (A.flip.ker.mkQ y) = B u (j y) := rfl

theorem mixed_agrees (z w) :
    d.mixed (d.carries.map z) w = Pairing.reduce A z w := by
  obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective z
  obtain ⟨y,rfl⟩ := A.flip.ker.mkQ_surjective w
  exact d.agrees x y

theorem mixed_left (z) (hz : ∀ w, d.mixed z w = 0) : z = 0 := by
  obtain ⟨u,rfl⟩ := B.ker.mkQ_surjective z
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_radical B _).mpr
    (d.left u fun y ↦ hz (A.flip.ker.mkQ y)))

theorem mixed_right (w) (hw : ∀ z, d.mixed z w = 0) : w = 0 :=
  Pairing.reduce_right A _ (fun z ↦ (d.mixed_agrees z w).symm.trans (hw _))

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]

omit [TopologicalSpace E] in
theorem continuous_mixed (hc : Continuous fun z : U × V ↦ B z.1 z.2) (hj : Continuous j) :
    Continuous fun z : Star B × Star A.flip ↦ d.mixed z.1 z.2 :=
  (Pairing.continuous_reduce hc).comp (continuous_id.prodMap (d.flip.carries.continuous hj))

end Tests
end BMSZ.Analysis.StarExact
