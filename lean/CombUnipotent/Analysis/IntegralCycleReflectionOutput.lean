import CombUnipotent.Analysis.IntegralCycleReflectionVacuum

/-! # The actual square condition on the output fibre of arbitrary dimension -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical

theorem derivative_of_basis {X I : Type*} [AddCommGroup X] [Module ℂ X]
    (B : Module.Basis I ℂ X) (T : ℂ → Module.End ℂ X) (a : ℂ) (φ : Module.Dual ℂ X)
    (h : ∀ i, HasDerivAt (fun z ↦ φ (T z (B i))) (a * φ (B i)) 0) (x : X) :
    HasDerivAt (fun z ↦ φ (T z x)) (a * φ x) 0 := by
  have hx : x ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact h i
  | zero =>
    simp only [map_zero,mul_zero]
    exact hasDerivAt_const _ _
  | add y z _ _ hy hz =>
    simp only [map_add,mul_add]
    exact hy.add hz
  | smul c y _ hy =>
    simp only [map_smul,smul_eq_mul]
    rw [mul_left_comm a c]
    exact hy.const_mul _

variable {V W G H : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C}
  {f : V →ₗ[ℂ] W} {xs : DualPart} {η : G →* ℂ} {b : Kind}
  {M N : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {v : G → M →+ M} {d : Polarized.Compatible s v}
  [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {w : H → N →+ N} {d' : Polarized.Compatible (dualCover t) w}

theorem output_admissible
    (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hv : VacuumSquares s t D.gradingSignature C.gradingSignature)
    (L : Splitting d (C.momentRight D f) b η)
    (E : Fibre N (C.momentLeft D f) ≃ₗ[ℂ] Output d t f)
    (he : ∀ (k : H) (hk : Central C (C.momentLeft D f) ((dualCover t).rep k)) (i : G)
      (m : s.Matches t f i k) (x : Fibre N (C.momentLeft D f)),
      E (d'.fibre (inverse_fixes hk) x) = actionAt d m (E x)) :
    FibreAdmissible d' (C.momentLeft D f) := by
  intro p hp k hk x φ
  obtain ⟨q,l,m,hl,hm⟩ := curve_partner hd hf hx hy h hp hk s
  obtain ⟨Q,hQ⟩ := L.output t
  let B := Q.map E.symm
  let T (z : ℂ) := d'.fibre (inverse_fixes (hk.central z))
  apply derivative_of_basis B (fun z ↦ (T z)^2) _ φ _ x
  intro i
  let a (z : ℂ) := t.vacuum (k z) * s.vacuum (l z) * (L.e i.val).action (l z)
  have hs (z : ℂ) : T z (B i) = a z • B i := by
    apply E.injective
    have hb : E (B i) = Q i := E.apply_symm_apply _
    unfold T
    rw [he (k z) (hk.central z) (l z) (hm z),map_smul,hb,hQ,
      PolarOrbit.action_mk,L.scalar,← mul_smul,map_smul]
  have ht (z : ℂ) : φ (((T z)^2) (B i)) = a z ^ 2 * φ (B i) := by
    rw [pow_two,mul_apply_eq_comp,hs,map_smul,hs,smul_smul,← pow_two,map_smul,smul_eq_mul]
  simp only [ht]
  exact (output_derivative hd hf hx hy h hv m hk hl (L.e i.val)).derivative.mul_const _

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
