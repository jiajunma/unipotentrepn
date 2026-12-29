import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeCompress

/-! # Cyclicity of the compressed operators from topological simplicity -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

namespace Hecke

variable {J : Type} [Finite J] (a : Admitted R A) (φ : J → tests R)

theorem compress_cyclic (s : A.Simple) (x : image a φ) (hx : x ≠ 0) :
    Submodule.span ℂ (Set.range fun l ↦ compress a φ l x) = ⊤ := by
  let M := Submodule.span ℂ (Set.range fun l ↦ compress a φ l x)
  let t := fun (j : J) (g : R.G) ↦ (probe a φ j).comp (operators A g)
  let N : Submodule ℂ A.V := ⨅ j, ⨅ g, M.comap (t j g).toLinearMap
  have hn (v : A.V) : v ∈ N ↔ ∀ j g, t j g v ∈ M := by
    simp only [N,Submodule.mem_iInf,Submodule.mem_comap,ContinuousLinearMap.coe_coe]
  have hc : IsClosed (N : Set A.V) := by
    have e : (N : Set A.V) = ⋂ j, ⋂ g, (t j g) ⁻¹' (M : Set (image a φ)) := by
      ext v
      simp only [Set.mem_iInter,Set.mem_preimage,SetLike.mem_coe,hn]
    rw [e]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun g ↦
      M.isClosed_of_finiteDimensional.preimage (t j g).continuous
  have hs : Stable A N := by
    intro g y hy
    apply (hn _).mpr
    intro j k
    have he := (hn y).mp hy j (k*g)
    change probe a φ j (operators A (k*g) y) ∈ M at he
    rw [map_mul] at he
    exact he
  have htop : N = ⊤ := (s.2 N hc hs).resolve_left (by
    intro h
    have hv : x.val ∈ N :=
      (hn _).mpr fun j g ↦ Submodule.subset_span ⟨(j,g),rfl⟩
    rw [h,Submodule.mem_bot] at hv
    exact hx (Subtype.ext hv))
  have hm : image a φ ≤ M.map (image a φ).subtype := by
    apply iSup_le
    intro j
    rintro _ ⟨y,rfl⟩
    have hy : y ∈ N := htop.symm ▸ Submodule.mem_top
    have he := (hn y).mp hy j 1
    change probe a φ j (operators A 1 y) ∈ M at he
    rw [map_one] at he
    exact ⟨probe a φ j y,he,rfl⟩
  apply top_unique
  intro y _
  obtain ⟨z,hz,he⟩ := hm y.prop
  exact (show z = y from Subtype.ext he) ▸ hz

end Hecke
end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
