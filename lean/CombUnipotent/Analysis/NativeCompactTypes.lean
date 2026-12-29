import CombUnipotent.Analysis.NativeAxes

/-! # Compact types of the normalized Schrödinger pair -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Fock Fock.Schrodinger
open BMSZ.ClassicalSpace MvPolynomial Module Symplectic Heisenberg
attribute [local instance] Two.model_poly dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) {ι : Type} [Fintype ι]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (C : Chart S.space A.space α β) {R : Fock.Oscillator S.space A.space β}
  {φ : Pol ι →ₗ[ℂ] Model P.dim}
  (ho : LinearMap.range β = S.space.polarization A.space)
  (hφi : Function.Injective φ) (h1 : φ 1 = Vacuum.vector P.dim)
  (hφ : ∀ w p, φ (R.op w p) = op P.model.basis w (φ p))

include ho hφi h1 hφ

theorem source_types :
    CompactTypes A.dk φ ((rightAction P.ω).comp A.native.K.subtype) (C.onTarget R) := by
  let _ := (pullback β α).toAlgebra
  have hβ : algebraMap (Poly S.V) (Pol ι) = pullback β α := rfl
  have := separating (X := Model P.dim)
  obtain ⟨χ, r, hc, he, q, hq, hq'⟩ :=
    P.compact_source (LinearMap.ker_eq_bot.mpr C.injective) ho hφi h1 hφ
  obtain ⟨hf, hn⟩ := C.source_motion r q hq hβ
    (fun k ↦ (A.native.defining.data.rep k.val).val⁻¹)
    (fun k ↦ A.space.isometryGroup.inv_mem (compact_matrix k).1)
    (inverse_covers (A := A)) hq'
  obtain ⟨ht⟩ := (P.native_axes C R ho).2
  refine r.compact_types φ _ χ he _ A.dk hc hβ hf hn ?_ (C.target_normal R ho hβ)
  apply r.commute φ ((rightAction P.ω).comp A.native.K.subtype) χ he _ ht.diff hφi
    (fun g k x ↦ (Symplectic.commutes P.ω g k.val x).symm)
  intro u p
  rw [Chart.onTarget, ht.act, Fock.Oscillator.realize_derived hφ]
  rfl

theorem target_types :
    CompactTypes S.dk φ ((Symplectic.target P.ω).act.comp S.native.K.subtype) (C.onSource R) := by
  let _ := (pullback α β).toAlgebra
  have hα : algebraMap (Poly A.V) (Pol ι) = pullback α β := rfl
  have := separating (X := Model P.dim)
  obtain ⟨χ, r, hc, he, q, hq, hq'⟩ :=
    P.compact_target (LinearMap.ker_eq_bot.mpr C.injective) ho hφi h1 hφ
  obtain ⟨hf, hn⟩ := C.target_motion r q hq hα
    (fun k ↦ (S.native.defining.data.rep k.val).val⁻¹)
    (fun k ↦ S.space.isometryGroup.inv_mem (compact_matrix k).1)
    (inverse_covers (A := S)) hq'
  obtain ⟨hs⟩ := (P.native_axes C R ho).1
  refine r.compact_types φ _ χ he _ S.dk hc hα hf hn ?_ (C.source_normal R ho hα)
  apply r.commute φ ((Symplectic.target P.ω).act.comp S.native.K.subtype) χ he _ hs.diff hφi
    (fun g k x ↦ Symplectic.commutes P.ω k.val g x)
  intro u p
  rw [Chart.onSource, hs.act, Fock.Oscillator.realize_derived hφ]
  rfl

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
