import CombUnipotent.Theory.SiegelSymRegularRecovery

/-! # Complete compact classification from the base stabilizer -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)
open Skew.Compact (column)
open Matrix (fromBlocks)
open Analysis.OpenCell.Compact
open Tube (FiniteFunction)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data) (h : D.Stabilizer)
include H h

theorem exhaustive : D.Exhaustive := by
  intro V hV
  obtain ⟨v,hv,hv'⟩ := V.ne_bot_iff.mp hV.nonzero
  obtain ⟨a,p,hp,rfl⟩ := D.realize H h v (compact_finite B hV.stable hV.finite hv)
  let U := V.comap (D.embed false a) ⊓ space n
  have hs : Proj.Stable U := fun r t q hq ↦
    ⟨D.congruence_rows H.rotations false a V hV.stable r t q hq.1,stable n r t q hq.2⟩
  have hn : U ≠ ⊥ := U.ne_bot_iff.mpr ⟨p,⟨hv,hp⟩,fun he ↦ hv' (by rw [he,map_zero])⟩
  obtain ⟨q,hq,hq',χ,hχ⟩ := highest_in hs inf_le_right hn
  obtain ⟨x,hx⟩ := even_weight hχ hq'
  have ho := dominant hx hq'
  obtain ⟨r,hr,c,rfl⟩ := canonical hx hq' ho
  have hc : c ≠ 0 := fun he ↦ hq' (by rw [he,zero_smul])
  have hrV : D.embed false a r ∈ V := by
    have ht : D.embed false a (c • r) ∈ V := hq.1
    rw [map_smul] at ht
    exact (V.smul_mem_iff hc).mp ht
  let y := fun i ↦ x i - a
  have hy : Antitone y := fun _ _ he ↦ sub_le_sub_right (ho he) _
  have he : liftWeight y a = x := by funext i; simp [liftWeight,y]
  have hr' : Model r (liftWeight y a) := by rwa [he]
  refine ⟨y,hy,?_⟩
  rw [D.label_eq H false hy hr']
  have ht := D.simple H false a hr
  have hl := generated_le hV.stable hrV
  exact le_antisymm hl (hV.simple _ hl ht.stable ht.nonzero)

def compact (H : D.Data) (h : D.Stabilizer) {d : ℕ} (hb : D.Boosts d) : CompactModel B n d :=
  ⟨D,D.types H (D.exhaustive H h),D.congruence_rows H.rotations,hb⟩

end Picture

end BMSZ.Theory.SiegelSymSpectrum
