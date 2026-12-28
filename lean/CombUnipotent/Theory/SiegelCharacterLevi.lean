import CombUnipotent.Theory.SiegelCharacterGenerators

/-! # The entire real or quaternionic general linear quotient of the Siegel parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open ClassicalSpace Siegel Siegel.Datum ContinuousLinearMap

variable {U I P V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {D : Datum I U} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  [AddCommGroup V] [Module ℂ V] (E : D.Paper V)

/-- The quotient map before choosing a basis. -/
def block : P →* centralizing E.J where
  toFun p := ⟨LinearEquiv.ofBijective (E.complexBlock (S.A p))
    ((Module.End.isUnit_iff _).mp ((E.unit_block _).mpr (S.topUnit p).isUnit)),
    fun v ↦ (E.commute_real _ v).symm⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change E.complexBlock (S.A 1) v = v
    rw [S.A_one,Quaternionic.eye]
  map_mul' p q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change E.complexBlock (S.A (p*q)) v = E.complexBlock (S.A p) (E.complexBlock (S.A q) v)
    rw [S.A_mul,Quaternionic.comp]

theorem block_action (p : P) (v : V) :
    (block S E p).val v = E.e.symm ((S.A p).val (E.e v)) := rfl

theorem block_eq {p q : P} (h : block S E p = block S E q) : S.A p = S.A q := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := E.e.surjective u
  apply E.e.symm.injective
  rw [← block_action,← block_action,h]

private def represent (g : centralizing E.J) : D.levi := by
  refine ⟨Symplectic.asReal E.e g.val.toLinearMap,(E.commutant _).mpr ⟨?_,?_⟩⟩
  · apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := E.e.surjective y
    rw [mul_def,mul_def,comp_apply,comp_apply,complexI_apply,
      Symplectic.asReal_apply,Symplectic.asReal_apply,complexI_apply,map_smul]
  · apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := E.e.surjective y
    rw [mul_def,mul_def,comp_apply,comp_apply,conjugationJ_apply,
      Symplectic.asReal_apply,Symplectic.asReal_apply,conjugationJ_apply]
    exact congrArg E.e (g.property x).symm

theorem block_onto : Function.Surjective (block S E) := by
  intro g
  have h : E.complexBlock (represent E g) = g.val.toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [E.block_apply]
    change E.e.symm (Symplectic.asReal E.e g.val.toLinearMap (E.e v)) = _
    rw [Symplectic.asReal_apply,E.e.symm_apply_apply]
  obtain ⟨p,hp⟩ := S.A_onto (represent E g) ((E.unit_block _).mp
    (by rw [h]; exact (Module.End.isUnit_iff _).mpr g.val.bijective))
  refine ⟨p,Subtype.ext (LinearEquiv.ext (fun v ↦ ?_))⟩
  change E.complexBlock (S.A p) v = g.val v
  rw [hp,h]
  rfl


/-- Triviality on the kernel of the defining representation suffices.
The unipotent radical contributes no new character. -/
theorem factor {χ : P →* ℂ} (hk : ∀ t, S.T t = 1 → χ t = 1) :
    ∃ ρ : centralizing E.J →* ℂ, χ = ρ.comp (block S E) := by
  have hf {p q : P} (h : block S E p = block S E q) : χ p = χ q := by
    have hu := S.shear_trivial χ hk _ (S.A_same (block_eq S E h.symm))
    calc
      χ p = χ (p * q⁻¹ * q) := by rw [inv_mul_cancel_right]
      _ = χ q := by rw [map_mul,hu,one_mul]
  choose r hr using block_onto S E
  let ρ : centralizing E.J →* ℂ :=
    { toFun := fun x ↦ χ (r x)
      map_one' := (hf ((hr 1).trans (map_one (block S E)).symm)).trans (map_one χ)
      map_mul' := fun x y ↦ by
        rw [← map_mul]
        exact hf (by rw [hr,map_mul,hr,hr]) }
  exact ⟨ρ,MonoidHom.ext (fun p ↦ hf (hr _).symm)⟩

end BMSZ.Theory.SiegelCharacter
