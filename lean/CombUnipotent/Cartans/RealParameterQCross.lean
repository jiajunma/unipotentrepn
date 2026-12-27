import CombUnipotent.Cartans.RealParameterBAction
import CombUnipotent.Cartans.RealParameterQParam

/-! # The complete tensor rule on a quaternionic Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}
variable {axial : Bool} {e : B ⊕ G ≃ I t s r} {d : Roots t s r}

variable (u : CartanSp.Cross B G) (x y : Param axial e d)

theorem residue_cross (q : SignedPerm (I t s r)) :
    residue e (q * (block e u)⁻¹) = residue e q :=
  funext fun i ↦ block_fixes e u (q.π.symm i)

theorem delta_parity (q f : SignedPerm (I t s r)) (i : I t s r) :
    Even (delta axial (d q) i) ↔ Even (delta axial (d f) i) := by
  rcases i with i|(j|a)
  · simpa only [delta,add_zero] using CartanB.Langlands.delta_parity d q f (inl i)
  · exact iff_of_true (compact_delta _ _ _ _) (compact_delta _ _ _ _)
  · exact Fin.elim0 a

/-- Twice the differential at the weight ν₀+ν. -/
def differentialAt (x : Param axial e d) (ν : B ⊕ G → ℤ) :=
  baseWeight axial e d x.chart + twice (lattice e x.chart ν)

def Cross : Prop :=
  y.chart = x.chart * (block e u)⁻¹ ∧
    ∀ ν, ∃ β, differentialAt y ν - differentialAt x ν = twice β ∧
      y.family.atWeight ν = x.family.atWeight ν * algebraic β

theorem cross_iff : Cross u x y ↔ y.chart = x.chart * (block e u)⁻¹ := by
  refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
  let β := fun i ↦ (baseWeight axial e d y.chart i - baseWeight axial e d x.chart i) / 2
  have hb : baseWeight axial e d y.chart = baseWeight axial e d x.chart + twice β := by
    funext i
    have he : Even (baseWeight axial e d y.chart i - baseWeight axial e d x.chart i) := by
      rw [Int.even_sub,weight_parity,weight_parity,h,residue_cross,delta_parity _ x.chart]
    obtain ⟨a,ha⟩ := he
    rw [Pi.add_apply,twice]
    unfold β
    omega
  intro ν
  refine ⟨displacement (lattice e x.chart) (lattice e y.chart) β ν,displacement_eq hb ν,
    Gamma.twist x.family y.family β hb ?_ ν⟩
  intro z
  rw [trivial_sign,trivial_sign]
  simp

theorem cross_unique : ∃! y, Cross u x y := by
  have hv : Directions.Colors (residue e (x.chart * (block e u)⁻¹)) := by
    rw [residue_cross]
    exact x.valid
  refine ⟨realize axial e d ⟨_,hv⟩,(cross_iff _ _ _).mpr rfl,?_⟩
  intro z hz
  exact Param.ext ((cross_iff _ _ _).mp hz)

end BMSZ.Counting.CartanQ.Langlands
