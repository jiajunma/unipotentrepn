import CombUnipotent.Analysis.OpenCellGeometryKernelLocality
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Compact transversals from the two commuting actions on the flag bundle -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Topology

variable {G X Y₀ : Type*} [Group G] [Group X] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y₀] {a : G → Y₀ → Y₀}

/-- Parametrization of the base of the intermediate induced bundle by
the inverse left G-action and the right compact X-action. -/
structure Orbit (a : G → Y₀ → Y₀) (X : Type*) [Group X] [TopologicalSpace X] where
  o : Y₀
  b : X → Y₀ → Y₀
  left : Continuous fun p : G × Y₀ ↦ a p.1 p.2
  right : Continuous fun p : X × Y₀ ↦ b p.1 p.2
  oneL : ∀ y, a 1 y = y
  oneR : ∀ y, b 1 y = y
  mulL : ∀ g h y, a h (a g y) = a (g*h) y
  mulR : ∀ k l y, b l (b k y) = b (k*l) y
  commute : ∀ g k y, b k (a g y) = a g (b k y)
  cover : ∀ y, ∃ g k, a g (b k o) = y

namespace Orbit
variable (O : Orbit a X)

theorem relative {g h : G} {k l : X} (e : a g (O.b k O.o) = a h (O.b l O.o)) :
    a (g * h⁻¹) O.o = O.b (l * k⁻¹) O.o := by
  have eq := congrArg (fun y ↦ O.b k⁻¹ (a h⁻¹ y)) e
  simpa only [O.mulL,mul_inv_cancel,O.oneL,O.commute,O.mulR,O.oneR] using eq

variable [IsTopologicalGroup G] [IsTopologicalGroup X] [SigmaCompactSpace G]
  [CompactSpace X] [T2Space Y₀] [BaireSpace Y₀]

theorem quotient : IsQuotientMap (fun z : G × X ↦ a z.1 (O.b z.2 O.o)) := by
  let : MulAction (G × X) Y₀ := {
    smul z y := a z.1⁻¹ (O.b z.2⁻¹ y)
    one_smul y := by
      change a (1 : G)⁻¹ (O.b (1 : X)⁻¹ y) = y
      simp [O.oneL,O.oneR]
    mul_smul z w y := by
      change a (z*w).1⁻¹ (O.b (z*w).2⁻¹ y) = a z.1⁻¹ (O.b z.2⁻¹ (a w.1⁻¹ (O.b w.2⁻¹ y)))
      simp [O.commute,O.mulL,O.mulR] }
  let : ContinuousSMul (G × X) Y₀ := ⟨O.left.comp (continuous_fst.fst.inv.prodMk
    (O.right.comp (continuous_fst.snd.inv.prodMk continuous_snd)))⟩
  have hc (z : G × X) : z⁻¹ • O.o = a z.1 (O.b z.2 O.o) := by
    change a (z⁻¹).1⁻¹ (O.b (z⁻¹).2⁻¹ O.o) = _
    simp
  have hu (y) : ∃ z : G × X, z • O.o = y := by
    obtain ⟨g,k,h⟩ := O.cover y
    exact ⟨(g,k)⁻¹,(hc _).trans h⟩
  let : MulAction.IsPretransitive (G × X) Y₀ := ⟨by
    intro x y
    obtain ⟨z,rfl⟩ := hu x
    obtain ⟨w,rfl⟩ := hu y
    exact ⟨w * z⁻¹,by rw [mul_smul,inv_smul_smul]⟩⟩
  have ho := (isOpenMap_smul_of_sigmaCompact O.o (G := G × X)).comp
    (Homeomorph.inv (G × X)).isOpenMap
  change IsOpenMap (fun z : G × X ↦ z⁻¹ • O.o) at ho
  rw [funext hc] at ho
  refine ho.isQuotientMap (O.left.comp (continuous_fst.prodMk
    (O.right.comp (continuous_snd.prodMk continuous_const)))) ?_
  intro y
  obtain ⟨g,k,h⟩ := O.cover y
  exact ⟨(g,k),h⟩

def slice {U Λ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [Fintype Λ] (d : OrthonormalBasis Λ ℝ U) {A : G → U →L[ℝ] U}
    (hm : ∀ g h u, A (g*h) u = A g (A h u))
    (hk : ∀ g k, a g O.o = O.b k O.o → ∃ L : U ≃ₗᵢ[ℝ] U, ∀ u, A g u = L u) :
    Slice a (radius d ∘ A) X where
  base k := O.b k O.o
  mul := O.mulL
  quotient := O.quotient
  agree g h k l e := by
    obtain ⟨L,hl⟩ := hk _ _ (O.relative e)
    apply radius_left d L
    intro u
    rw [← hl,← hm,inv_mul_cancel_right]

end Orbit
end BMSZ.Analysis.OpenCell.Induction
