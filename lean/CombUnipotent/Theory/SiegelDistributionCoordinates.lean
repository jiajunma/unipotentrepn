import CombUnipotent.Theory.SiegelDistributionEvaluation

/-! # Complexifying the real position coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed
open Real (exp)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  (P : SiegelSeed.Frame C) (h : C.IsHoweDual D) {n : ℕ}
  (F : Adapted (C.howeSpace D h) n)
open CompactFrame
variable {P h F} {k : K n} (a : Aligned P h F k)

def tube (P : SiegelSeed.Frame C) (F : Adapted (C.howeSpace D h) n) (k : K n) :
    (P.X →ₗ[ℂ] W) →ₗ[ℂ] (Fin n → ℂ) where
  toFun r i := F.coordinates (U k) (r.comp (P.X.projectionOnto P.Y P.split)) (i,true)
  map_add' r s := by rw [LinearMap.add_comp,map_add]; rfl
  map_smul' z r := by rw [LinearMap.smul_comp,map_smul]; rfl

include a in
theorem tube_res (r : V →ₗ[ℂ] W) :
    tube P F k (r.comp P.X.subtype) = fun i ↦ F.coordinates (U k) r (i,true) := by
  have he : Suppressed P.X (r.comp P.proj - r) := by
    intro x hx
    rw [LinearMap.sub_apply,LinearMap.comp_apply,P.proj_X hx,sub_self]
  funext i
  have hi := a.first _ he i
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at hi
  exact hi

include a in
theorem tube_bijective : Function.Bijective (tube P F k) := by
  constructor
  · intro r s he
    have hs : Suppressed P.X (r.comp (P.X.projectionOnto P.Y P.split) -
        s.comp (P.X.projectionOnto P.Y P.split)) := by
      apply (first_zero a _).mp
      intro i
      rw [map_sub,Pi.sub_apply,sub_eq_zero]
      exact congrFun he i
    ext x
    have hv : (P.X.projectionOnto P.Y P.split) x.val = x :=
      Subtype.ext (P.proj_X x.prop)
    simpa only [LinearMap.sub_apply,LinearMap.comp_apply,hv,sub_eq_zero] using hs x x.prop
  intro v
  let r := (F.coordinates (U k)).symm (fun i ↦ v i.1)
  refine ⟨r.comp P.X.subtype,?_⟩
  rw [tube_res a]
  simp [r]

def encode : (P.X →ₗ[ℂ] W) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (tube P F k) (tube_bijective a)

def extend (x : Analysis.Coord n) : Fin n → ℂ := fun i ↦ (x i : ℂ)

theorem encode_decode (x y : Analysis.Coord n) :
    encode a ((decode F k (x,y)).comp P.X.subtype) = extend x := by
  change tube P F k _ = _
  rw [tube_res a,coordinates_decode]
  rfl

end BMSZ.Theory.SiegelDistribution
