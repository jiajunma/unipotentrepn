import CombUnipotent.Analysis.IntegralTenIrreducible
import CombUnipotent.Analysis.IntegralTenKernel
import CombUnipotent.Analysis.QuotientDualBound

/-! # Unitary forms and bounds under the full-to-integral comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {r : G →* (Y →L[ℂ] Y)} {q : X →L[ℂ] Y}

def transported (q : X →L[ℂ] Y) (C : Form Y) : Form X where
  toFun x := (C (q x)).comp q.toLinearMap
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem pull_unitary {C : Form Y} (h : UnitaryForm (fun g ↦ r g) C)
    (hi : Function.Injective q) (he : ∀ g x, q (t g x) = r g (q x)) :
    UnitaryForm (fun g ↦ t g) (transported q C) where
  continuous := h.continuous.comp
    ((q.continuous.comp continuous_fst).prodMk (q.continuous.comp continuous_snd))
  hermitian x y := h.hermitian _ _
  positive x hx := h.positive (q x) (fun e ↦ hx (hi (e.trans (map_zero q).symm)))
  invariant g x y := by
    change C (q (t g x)) (q (t g y)) = C (q x) (q y)
    rw [he,he,h.invariant]

theorem push_irreducible (h : Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (hq : Function.Surjective q) (he : ∀ g x, q (t g x) = r g (q x)) :
    Positive.Irreducible (fun g ↦ (r g).toLinearMap) := by
  intro S hc hs
  have hu (g : G) (x) (hx : x ∈ S.comap q.toLinearMap) :
      (t g).toLinearMap x ∈ S.comap q.toLinearMap := by
    change q (t g x) ∈ S
    rw [he]
    exact hs _ _ hx
  rcases h _ (hc.preimage q.continuous) hu with hl | hl
  · left
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := hq y
    have hz : x = 0 := (Submodule.eq_bot_iff _).mp hl x hy
    rw [hz,map_zero]
  · right
    rw [eq_top_iff]
    intro y _
    obtain ⟨x,rfl⟩ := hq y
    exact (show x ∈ S.comap q.toLinearMap from hl.symm ▸ Submodule.mem_top)

open RadialPolynomial
variable {n : ℕ} {c η : ℝ} {Ξ : Coord n → ℝ} {α : Type*} {a : G → Coord n}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] {geo : Geometry a α}

theorem pull_paired {C : Pairing Y W} {σ : G → W →L[ℂ] W}
    (h : QuotientDual.Paired (fun g ↦ r g) σ C) (hi : Function.Injective q) (hq : Function.Surjective q)
    (he : ∀ g x, q (t g x) = r g (q x)) :
    QuotientDual.Paired (fun g ↦ t g) σ (C.comp q.toLinearMap) where
  continuous := h.continuous.comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)
  left x hx := hi ((h.left _ hx).trans (map_zero q).symm)
  right w hw := h.right _ (by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact hw x)
  adjoint g x w := by
    change C (q x) (σ g w) = C (q (t g⁻¹ x)) w
    rw [he,h.adjoint]

theorem pull_bound {C : Pairing Y W} (h : Bounded geo c η Ξ (fun g ↦ r g) C)
    (he : ∀ g x, q (t g x) = r g (q x)) :
    Bounded geo c η Ξ (fun g ↦ t g) (C.comp q.toLinearMap) := by
  obtain ⟨Φ,p,p',hp,hΦ,pc,pc',b⟩ := h
  refine ⟨Φ,p.comp q.toLinearMap,p',hp,hΦ,pc.comp q.continuous,pc',fun g x w ↦ ?_⟩
  change ‖C (q (t g x)) w‖ ≤ p (q x) * p' w * Φ g
  rw [he]
  exact b _ _ _

end InductionStep

end BMSZ.Analysis.SectionTen
