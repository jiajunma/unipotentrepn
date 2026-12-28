import CombUnipotent.Theory.GoodIntegralOscillatorCWObjects

/-! # Finite-rank compact averages on closed subquotients -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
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

theorem Object.rank (h : Object R A) (m : LiftMultiplicity R) :
    CW.Rank R (operators A) := by
  induction h with
  | base _ h => exact h.rank m
  | @sub A h N c e ih =>
    intro κ hk hf
    obtain ⟨S,hS,hs⟩ := ih κ hk hf
    let T := S.comap N.subtype
    let j : T →ₗ[ℂ] S := N.subtype.restrict (fun _ h ↦ h)
    have hj : Function.Injective j :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : S ↦ y.val) h))
    have hj' : FiniteDimensional ℂ T := FiniteDimensional.of_injective j hj
    refine ⟨T,hj',fun x ↦ ?_⟩
    obtain ⟨v,hv⟩ := (h.sub N c e).accepts κ hk x
    obtain ⟨w,hw,he⟩ := hs x.val
    have := h.dual
    have eq : w = v.val := (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      fun L ↦ (he L).trans (hv (L.comp N.subtypeL)).symm
    exact ⟨v,show v.val ∈ S from eq ▸ hw,hv⟩
  | @quotient A _ N _ _ ih =>
    intro κ hk hf
    obtain ⟨S,hS,hs⟩ := ih κ hk hf
    refine ⟨S.map N.mkQ,inferInstanceAs (FiniteDimensional ℂ (S.map N.mkQ)),fun x ↦ ?_⟩
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    obtain ⟨v,hv,he⟩ := hs y
    exact ⟨N.mkQ v,⟨v,hv,rfl⟩,fun L ↦ he (L.comp N.mkQL)⟩

theorem Object.weak (h : Object R A) {κ : R.native.K → ℂ} (hk : Continuous κ)
    (L : A.V →L[ℂ] ℂ) : Continuous fun x ↦
      ∫ k, κ k * L (operators A (R.native.K.subtype k)⁻¹ x) ∂R.dk := by
  let : UniformSpace A.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup A.V := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := h.frechet
  have : BaireSpace A.V := frechet_baire _
  let Φ (k : R.native.K) := κ k • L.comp (operators A (R.native.K.subtype k)⁻¹)
  have hc (x : A.V) : Continuous fun k ↦ Φ k x := hk.mul (L.continuous.comp (h.inverse x))
  exact OpenCell.Induction.Packing.continuous_integral (ds := R.dk)
    Φ (fun x ↦ (hc x).aestronglyMeasurable) (fun _ ↦ 1) (fun _ ↦ one_pos)
    (integrable_const _) (by
      intro x
      simp only [one_mul]
      exact (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous (hc x))

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
