import CombUnipotent.Theory.GoodOscillatorSmooth
import CombUnipotent.Theory.GoodDirectionsTangent

/-! # Polarization coordinates and differentiation along arbitrary real directions -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator

variable {l : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {A : ClassicalSpace W} {B : ClassicalSpace V} {hd : A.IsHoweDual B}
    {F : Adapted (A.howeSpace B hd) l}

/-- Coordinates in the polarization can be chosen independently of the
associated-cycle problem. No good filtration or orbit hypothesis is used. -/
theorem in_polarization (T : Line F) (hh : ∀ t, Diagonal (T.move t)) :
    ∃ Z : Model l →L[ℂ] Model l, ∀ u (L : Model l →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L ((T.move t).op u)) (L (Z u)) 0 := by
  let e := (Module.finBasis ℂ (A.polarization B)).equivFun.symm
  let b := (A.polarization B).subtype.comp e.toLinearMap
  have hi : Function.Injective b := Subtype.val_injective.comp e.injective
  have ho : LinearMap.range b = A.polarization B := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact (e u).prop
    intro h
    exact ⟨e.symm ⟨x,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)⟩
  have c : Fock.Chart A B ((A.bilAdjoint B).comp b) b :=
    ⟨hd,fun z ↦ (e z).prop,hi,fun _ ↦ rfl⟩
  obtain ⟨R⟩ := Fock.Oscillator.exists_oscillator c
  exact weak R (LinearMap.ker_eq_bot.mpr hi) ho T hh

variable {S : ClassicalGroup} {γ : ℝ → S.G}

theorem real_tangent (h : Direction γ) :
    ∃ Z : S.space.g, ∀ L : Module.Dual ℂ (Module.End ℂ S.V),
      HasDerivAt (fun t ↦ L (S.native.defining.data.rep (γ t)).val.toLinearMap) (L Z.val) 0 := by
  obtain ⟨X,hX⟩ := GoodDirections.exponential h
  have hx : HasDerivAt (S.native.represent ∘ γ) (matrices S.space X.val) 0 := by
    rw [show S.native.represent ∘ γ = _ from funext hX]
    exact GoodDirections.exp_derivative (S := S) _
  refine ⟨⟨X.val,X.prop.1⟩,fun L ↦ ?_⟩
  let B := ((L.restrictScalars ℝ).comp (matrices S.space).symm.toLinearMap).toContinuousLinearMap
  have hv := B.hasFDerivAt.comp_hasDerivAt (0:ℝ) hx
  have he (Y) : B (matrices S.space Y) = L Y := by
    change L ((matrices S.space).symm (matrices S.space Y)) = _
    rw [AlgEquiv.symm_apply_apply]
  change HasDerivAt (fun t ↦ B (matrices S.space
    (S.native.defining.data.rep (γ t)).val.toLinearMap)) (B (matrices S.space X.val)) 0 at hv
  rw [show (fun t ↦ B (matrices S.space
        (S.native.defining.data.rep (γ t)).val.toLinearMap)) =
        (fun t ↦ L (S.native.defining.data.rep (γ t)).val.toLinearMap) from
          funext fun _ ↦ he _,he] at hv
  exact hv

end BMSZ.Theory.GoodOscillator
