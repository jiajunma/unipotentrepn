import CombUnipotent.Theory.SiegelCharacterZero

/-! # The residual action on the vacuum line -/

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

private theorem span_vacuum {n : ℕ} (h : n = 0) (x : Analysis.Model n) :
    ∃ t : ℂ, x = t • Vacuum.vector n := by
  subst n
  refine ⟨x 0,?_⟩
  ext y
  rw [Subsingleton.elim y 0]
  change x 0 = x 0 * Vacuum.vector 0 0
  simp [Vacuum.vector_apply,Vacuum.normal,Vacuum.exponent]

include hk in
theorem vacuum_fixed (a : R.native.K) :
    ((Z.d r).ambient.atPoint (a.val,1)).op (Vacuum.vector (Z.n r)) = Vacuum.vector (Z.n r) := by
  have he : (Z.H r).sig.p = (Z.H r).sig.q := by
    have h := lower_dim Z hk r
    rw [Signature.dim] at h
    omega
  let N := (Z.d r).normalization (Z.phase r)
  have hz : zeta N.d N.a a.val 1 = 1 := by
    rw [zeta,CompactLine.one,one_zpow,mul_one,exponent_balanced _ he,neg_zero,zpow_zero]
  exact (N.doubled a.val a.prop 1 (Kernel.compact _).one_mem).trans (by rw [hz,one_smul])

include hk in
theorem compact_fixed (a : R.native.K) (x : Z.space r) :
    trivialAction (Z.d r).ambient a.val x = x := by
  obtain ⟨z,rfl⟩ := (relations (Symplectic.source (Z.d r).ambient)).mkQ_surjective x
  obtain ⟨t,ht⟩ := span_vacuum (lower_modes Z hk r).2.2 z
  have hh : ((Z.d r).ambient.atPoint (a.val,1)).op z = z := by
    rw [ht,map_smul,vacuum_fixed Z hk r]
  exact congrArg (relations (Symplectic.source (Z.d r).ambient)).mkQ hh

include hk in
theorem lower_compact [Fintype I] (a : R.native.K) (x : ∀ r, Z.space r) :
    Z.action a.val x = x :=
  funext fun i ↦ compact_fixed Z hk i a (x i)

include hk in
theorem lower_irr :
    Positive.Irreducible (trivialFull (Z.d r).ambient) := by
  obtain ⟨e⟩ := lower_line Z hk r
  intro M _ _
  by_cases h : M = ⊥
  · exact .inl h
  right
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hu : e x ≠ 0 := fun he ↦ hn (e.injective (he.trans (map_zero e).symm))
  apply top_unique
  intro y _
  have hy : (e y / e x) • x = y := by
    apply e.injective
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hu]
  exact hy ▸ M.smul_mem _ hx

end BMSZ.Theory.SiegelCharacter
