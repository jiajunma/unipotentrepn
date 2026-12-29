import CombUnipotent.LeviExtension.FibreMap
import CombUnipotent.LeviExtension.ScalarRetraction

/-! # Fibre ranks of all layers away from the quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical

variable {V E F : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module (Poly V) E] [AddCommGroup F] [Module (Poly V) F]
  [Module ℂ E] [IsScalarTower ℂ (Poly V) E]
  [Module ℂ F] [IsScalarTower ℂ (Poly V) F]

omit [Module ℂ F] [IsScalarTower ℂ (Poly V) F] in
theorem fibre_left_inverse (f : E →ₗ[Poly V] F) (g : F →ₗ[Poly V] E)
    {x : Module.End ℂ V} {c : Poly V} (hc : ev x c = 1) (h : ∀ z, g (f z) = c • z) :
    Function.LeftInverse (fibre_map g (Moment.point x).asIdeal)
      (fibre_map f (Moment.point x).asIdeal) := by
  intro z
  obtain ⟨y,rfl⟩ := (multiple E (Moment.point x).asIdeal).mkQ_surjective z
  rw [fibre_map_mk,fibre_map_mk,h,map_smul,scalar_fibre E, hc,one_smul]

/-- Off the quotient the ranks of all orbit ideal layers agree.
The quotient need not be supported in the prescribed orbit closure. -/
theorem fibre_rank_off_quotient {Q : Type*} [AddCommGroup Q] [Module (Poly V) Q]
    [Module.Finite (Poly V) Q] (f : E →ₗ[Poly V] F) (q : F →ₗ[Poly V] Q)
    (hf : Function.Injective f) (hex : f.range = q.ker)
    {x : Module.End ℂ V} (ho : Moment.point x ∉ Module.support (Poly V) Q)
    {I : Ideal (Poly V)} (hI : I ≤ (Moment.point x).asIdeal) (n : ℕ) :
    finrank ℂ (Fibre (Layer E I n) x) = finrank ℂ (Fibre (Layer F I n) x) := by
  obtain ⟨c,g,hc,hg,hf'⟩ := scalar_retraction f q hf hex ho
  let u := power_restriction f I n
  let v := power_restriction g I n
  have hl := fibre_left_inverse u v hc (power_composite f g c hg I n)
  have hr := fibre_left_inverse v u hc (power_composite g f c hf' I n)
  let e := LinearEquiv.ofBijective (fibre_map u (Moment.point x).asIdeal)
    ⟨hl.injective,hr.surjective⟩
  rw [fibre_rank E hI n,fibre_rank F hI n]
  exact (e.restrictScalars ℂ).finrank_eq

end BMSZ.Theory.LeviExtension
