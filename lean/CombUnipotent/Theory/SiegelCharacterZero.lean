import CombUnipotent.Theory.SiegelCharacterKernel
import CombUnipotent.Analysis.IntegralTenZero

/-! # Zero-dimensional oscillator diagrams at the lower endpoint -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Analysis.Symplectic Analysis.Symplectic.Two Analysis.Heisenberg
open QuotientDual RootDensity Module
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {I : Type} (Z : F.Residue I) (hk : xs.sum = 2) (r : I)

theorem zero_signature (hk : xs.sum = 2) (i : Lower xs) : i.val = (0,0) := by
  have h := (lower_signatures i.val).mp i.prop
  exact Prod.ext (by simp; omega) (by simp; omega)

abbrev endpoint (hk : xs.sum = 2) : Unique (Lower xs) where
  default := ⟨(0,0),(lower_signatures _).mpr (by simp [hk,Orbit.bothEven])⟩
  uniq i := Subtype.ext (zero_signature hk i)

include hk in
theorem lower_dim : (Z.H r).sig.dim = 0 := by
  have h := Z.size r
  omega

include hk in
theorem lower_space : finrank ℂ (Z.H r).V = 0 := by
  rw [← (Z.H r).space.gradingSignature_sum,(Z.H r).native.matched.signature]
  exact lower_dim Z hk r

include hk in
theorem lower_group : Subsingleton (Z.H r).G := by
  have := Module.finrank_zero_iff.mp (lower_space Z hk r)
  refine ⟨fun x y ↦ ?_⟩
  apply (Z.phase r).middle.linear (by rw [Z.kind]; decide)
  apply (Z.H r).matrix.rep.injective
  apply Subtype.ext
  apply LinearEquiv.ext
  exact fun _ ↦ Subsingleton.elim _ _

include hk in
theorem lower_modes : Z.l r = 0 ∧ Z.m r = 0 ∧ Z.n r = 0 := by
  have a := (Z.d r).D.basis.e.finrank_eq
  have b := (Z.d r).D'.basis.e.finrank_eq
  have c := (Z.d r).D₀.basis.e.finrank_eq
  change finrank ℂ (CPhase (Z.l r)) = finrank ℂ ((Z.H r).V →ₗ[ℂ] A.V) at a
  change finrank ℂ (CPhase (Z.m r)) = finrank ℂ (U.V →ₗ[ℂ] (Z.H r).V) at b
  change finrank ℂ (CPhase (Z.n r)) = finrank ℂ (R.V →ₗ[ℂ] (Z.H r).V) at c
  simp only [CPhase,finrank_pi,finrank_linearMap,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,lower_space Z hk r,zero_mul,mul_zero] at a b c
  omega

include hk in
theorem lower_relations : relations (Symplectic.source (Z.d r).ambient) = ⊥ := by
  have := lower_group Z hk r
  apply le_bot_iff.mp
  refine Submodule.topologicalClosure_minimal _ ?_ (by simp)
  rw [Submodule.span_le]
  rintro _ ⟨g,x,rfl⟩
  change ((Z.d r).ambient.atPoint (1,g)).op x - x ∈ (⊥ : Submodule ℂ _)
  rw [Subsingleton.elim g 1,show ((1:R.G),(1:(Z.H r).G)) = 1 from rfl,
    (Z.d r).ambient.one,sub_self]
  exact Submodule.zero_mem _


include hk in
theorem lower_line : Nonempty (Z.space r ≃L[ℂ] ℂ) := by
  let N := relations (Symplectic.source (Z.d r).ambient)
  have hj : Function.Injective N.mkQ :=
    LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ N).trans (lower_relations Z hk r))
  let e := LinearEquiv.ofBijective N.mkQ ⟨hj,N.mkQ_surjective⟩
  have hc : Continuous e.symm := by
    rw [N.isQuotientMap_mkQ.continuous_iff]
    change Continuous (e.symm ∘ e)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact continuous_id
  let f : Analysis.Model (Z.n r) ≃L[ℂ] ℂ := Classical.choice (by
    rw [(lower_modes Z hk r).2.2]
    exact model_zero)
  let a : Analysis.Model (Z.n r) ≃L[ℂ] Z.space r := ⟨e,N.continuous_mkQ,hc⟩
  exact ⟨a.symm.trans f⟩

end BMSZ.Theory.SiegelCharacter
