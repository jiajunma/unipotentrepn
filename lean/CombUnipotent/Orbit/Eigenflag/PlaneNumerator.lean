import CombUnipotent.Orbit.Eigenflag.PlaneOperator
import CombUnipotent.Orbit.Eigenflag.PluckerReconstruction

/-! # Polynomial reconstruction without dividing at the central fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {s : ℂ} {W : Fin k → V} {L : Fin k → Dual ℂ V}
  {p : Brackets V k}

/-- The exterior vector of the columns of the polynomial
operator applied to an arbitrary tuple of vectors. -/
def plane_numerator (Y : Module.End ℂ V) (s : ℂ) (n : ℕ) (W : Fin k → V) :=
  plucker (fun j ↦ plane_operator Y s n (W j))

theorem incidence.numerator_line (hi : incidence C xs k T s P) (W : Fin k → V) :
    plane_line P (plane_numerator T s xs.length W) :=
  ⟨hi.2.2.1,_,1,fun _ ↦ hi.operator_mem _,(one_smul _ _).symm⟩

theorem incidence.numerator_eq (hi : incidence C xs k T s P)
    (hp : plane_line P p) (he : p L = 1) (W : Fin k → V) :
    plane_numerator T s xs.length W = plane_numerator T s xs.length W L • p := by
  have hn : p L ≠ 0 := he ▸ one_ne_zero
  have hu := plucker_reconstruction hp hn
  rw [he,one_smul] at hu
  exact ((hi.numerator_line W).change (normalized_test hn) (hp.recover hn)).trans
    (congrArg (plane_numerator T s xs.length W L • ·) hu.symm)

/-- For nonzero scalar, every normalized tensor is attained. -/
theorem incidence.numerator_attained (hi : incidence C xs k T s P)
    (hp : plane_line P p) (he : p L = 1) (hs : s ≠ 0) :
    ∃ W : Fin k → V, plane_numerator T s xs.length W = p := by
  have hn : p L ≠ 0 := he ▸ one_ne_zero
  let c := 2 * s^(xs.length+1)
  have hc : c ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hs)
  let w := normalized_columns L p
  refine ⟨fun j ↦ c⁻¹ • w j,?_⟩
  have heq : (fun j ↦ plane_operator T s xs.length (c⁻¹ • w j)) = w := by
    funext j
    have hm : w j ∈ P := (hp.recover hn) ▸ Submodule.subset_span (Set.mem_range_self j)
    rw [map_smul,hi.operator_eq hm]
    exact inv_smul_smul₀ hc (w j)
  have ht := plucker_reconstruction hp hn
  rw [he,one_smul] at ht
  unfold plane_numerator
  rw [heq]
  exact ht.symm

end BMSZ.Orbit.Eigenflag
