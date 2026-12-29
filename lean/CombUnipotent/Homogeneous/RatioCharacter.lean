import CombUnipotent.Homogeneous.DeterminantDatum
import CombUnipotent.Analysis.IntegralCycleReflectionChange

/-! # The polynomial quotient of two vacuum normalizations -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]
  (h : s.rep = t.rep) (a : Correction s η) (d : Correction t η)

open Stabilizer Graded.Levi Orbit.MYD _root_.ILS

include h a d

/-- The vacuum quotient factors through an algebraic character of each
matrix stabilizer. This works with either number of sheets. -/
theorem ratio_character (x : Module.End ℂ V) :
    ∃ A : isotropy C x →* ℂ, AlgebraicOn A ∧
      ∀ i, ∀ hi : Central C x (s.rep i),
        A ⟨s.rep i,s.compact i,hi⟩ * s.vacuum i = t.vacuum i := by
  obtain ⟨f,hf⟩ := vacuum_ratio h a d
  let u : isotropy C x → ℂ := fun g ↦ ev g.val.toLinearMap f
  have hu (i : G) (hi : Central C x (s.rep i)) :
      u ⟨s.rep i,s.compact i,hi⟩ * s.vacuum i = t.vacuum i := hf i
  have h1 : u 1 = 1 := by
    have hz := hf 1
    rw [map_one,map_one,map_one,mul_one] at hz
    exact hz
  have hm (g k : isotropy C x) : u (g * k) = u g * u k := by
    obtain ⟨g,hg,hx⟩ := g
    obtain ⟨k,hk,hy⟩ := k
    obtain ⟨i,rfl⟩ := s.onto _ hg
    obtain ⟨j,rfl⟩ := s.onto _ hk
    apply mul_right_cancel₀ (char_nonzero s.vacuum (i*j))
    have hl := hf (i*j)
    rw [map_mul] at hl
    refine hl.trans ?_
    rw [map_mul,map_mul,mul_mul_mul_comm (u _) (u _),hu i hx,hu j hy]
  exact ⟨⟨⟨u,h1⟩,hm⟩,⟨f,fun _ ↦ rfl⟩,hu⟩

end BMSZ.Homogeneous
