import CombUnipotent.AC.Domain

/-! # Finite generation in the actual slice coordinate ring -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

open MvPolynomial

/-- Factorization through the coordinate ring of the vector space
of noncompact directions, with all ambient linear forms as generators. -/
def OnSlice (Q : ClassicalSpace V) (M : Type) [AddCommGroup M] [Module (Poly V) M] : Prop :=
  ∀ p : Poly V, (∀ x ∈ Q.p, ev x p = 0) → p ∈ Module.annihilator (Poly V) M

omit [FiniteDimensional ℂ V] in
theorem onSlice_of_reduced (hi : output Q xs ≤ Module.annihilator (Poly V) M) :
    OnSlice Q M := fun _ h ↦ hi (fun x hx _ ↦ h x hx)

variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

/-- Express the action of every formal indeterminate as a linear
combination of those indexed by one finite basis of linear forms. -/
theorem OnSlice.noetherian [Module.Finite (Poly V) M] (h : OnSlice Q M) :
    IsNoetherian (Poly V) M := by
  let b := Module.finBasis ℂ (Coordinate V)
  apply noetherian_of_expansions b
  intro i
  let r := b.repr i
  let p : Poly V := ∑ j, C (r j) * X (b j)
  have hi : X i - p ∈ Module.annihilator (Poly V) M := by
    apply h
    intro x _
    have hx := LinearMap.congr_fun (b.sum_repr i) x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hx
    simp only [ev,p,map_sub,map_sum,map_mul,eval_C,eval_X]
    exact sub_eq_zero.mpr hx.symm
  refine ⟨r,fun x ↦ ?_⟩
  have he := Module.mem_annihilator.mp hi x
  rw [sub_smul,sub_eq_zero] at he
  rw [he]
  unfold p
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_smul,← algebraMap_eq,IsScalarTower.algebraMap_smul]

theorem onSlice_valid [Module.Finite (Poly V) M] (d : Compatible s v)
    (hr : Rational s (compactOp d)) (h : OnSlice Q M)
    (hp : ∃ n, power M (output Q xs) n = ⊥) : Domain s xs v :=
  domain_iff.mpr ⟨h.noetherian,hp,d,hr⟩

theorem reduced_valid [Module.Finite (Poly V) M] (d : Compatible s v)
    (hr : Rational s (compactOp d)) (hi : output Q xs ≤ Module.annihilator (Poly V) M) :
    Domain s xs v :=
  onSlice_valid d hr (onSlice_of_reduced hi) ⟨1,power_iff.mpr (by rwa [pow_one])⟩

end BMSZ.AC.Mixed
