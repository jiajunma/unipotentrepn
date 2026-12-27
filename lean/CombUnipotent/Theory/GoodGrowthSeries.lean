import CombUnipotent.Theory.GoodGrowthTransfer

/-! # Uniform moderate growth for every painted sequence -/

noncomputable section

namespace BMSZ.Theory.GoodGrowth
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open Analysis.QuotientDual Analysis.Symplectic.RadialGrowth
open Topology

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}

def Moderate (Y : Smooth S) := Uniform (weight S.native.coord) Y.π

theorem scalar (L : Line X) : Moderate X := by
  intro p hp
  refine ⟨0,p,hp,fun g x ↦ ?_⟩
  have e : X.π g x = L.character.val g • x := by
    apply L.coord.injective
    rw [L.equivariant,map_smul,smul_eq_mul]
  rw [e,map_smul_eq_mul,L.character.unit,one_mul,pow_zero,one_mul]

theorem quotient (T : Theta S X n) :
    Uniform (weight S.native.coord) (full T.Ω T.input) :=
  transfer (fun _ ↦ Real.exp_pos _)
    ((oscillator T.pair T.descent.dual).right_tensor (fun _ ↦ Real.exp_pos _) X.E)
      (differences T.Ω T.input).mkQL (differences T.Ω T.input).isOpenMap_mkQ (fun _ _ ↦ rfl)

theorem twist {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] [ContinuousSMul ℂ V]
    {π : G →* (V →L[ℂ] V)} {w : G → ℝ} (h : Uniform w π) (χ : UnitaryCharacter G) :
    Uniform w (χ.twist π) := by
  intro p hp
  obtain ⟨k,q,hq,hb⟩ := h p hp
  refine ⟨k,q,hq,fun g x ↦ ?_⟩
  change p (χ.val g • π g x) ≤ _
  rw [map_smul_eq_mul,χ.unit,one_mul]
  exact hb g x

theorem lifted (T : Theta S X n) : Moderate T.rep :=
  twist (quotient T) T.after

theorem series {xs : DualPart} {p : Paint xs} {Y : Smooth S} (h : Series p Y) :
    Moderate Y := by
  cases h with
  | empty _ _ L _ => exact scalar L
  | next _ _ t _ _ => exact lifted t

end BMSZ.Theory.GoodGrowth
