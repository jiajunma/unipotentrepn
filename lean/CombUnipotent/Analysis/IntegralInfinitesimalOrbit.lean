import CombUnipotent.Analysis.IntegralInfinitesimalSandwich

/-! # Derivations along commutators preserve the ideal of the rank locus -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T B : Module.End ℂ V}
  {xs : DualPart}

theorem orbital [FiniteDimensional ℂ V] (ht : Below T xs) (q : Module.End ℂ V) {p : Poly V}
    (hp : p ∈ rankIdeal Set.univ xs) :
    direction (point T) (point (q*T - T*q)) p = 0 := by
  let b := Module.finBasis ℂ V
  let f (i) := (b.coord i).smulRight (q (b i))
  have hf (i) : f i * f i = b.coord i (q (b i)) • f i := by
    ext x
    rw [mul_apply_eq_comp,LinearMap.smul_apply]
    simp only [f,LinearMap.smulRight_apply,map_smul,smul_smul,mul_comm]
  have hq : ∑ i, f i = q := by
    ext x
    conv_rhs => rw [← b.sum_repr x]
    simp only [LinearMap.sum_apply,f,LinearMap.smulRight_apply,map_sum,map_smul,Basis.coord_apply]
  rw [← hq]
  generalize (Finset.univ : Finset (Fin (finrank ℂ V))) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,zero_mul,mul_zero,sub_zero,
      show point (0 : Module.End ℂ V) = 0 by ext i; simp [point],direction_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has,add_mul,mul_add,add_sub_add_comm,
      show point (f a*T-T*f a + ((∑ i ∈ s, f i)*T-T*(∑ i ∈ s, f i))) =
        point (f a*T-T*f a) + point ((∑ i ∈ s, f i)*T-T*(∑ i ∈ s, f i)) by ext i; simp [point],
      direction_add,rank_one ht (hf a) hp,ih,zero_add]

def ad (q : Module.End ℂ V) : Module.End ℂ (Module.End ℂ V) where
  toFun := fun T ↦ q*T-T*q
  map_add' := by intro x y; rw [mul_add,add_mul,add_sub_add_comm]
  map_smul' := by intro t x; rw [mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]

def field (q : Module.End ℂ V) : Jacobian.VectorField (Coordinate V) :=
  mkDerivation ℂ (fun a ↦ X (a.comp (ad q)))

theorem field_jet (q T : Module.End ℂ V) :
    Jet (point T) (point (q*T-T*q)) (fun p ↦ ev T (field q p)) := by
  apply jet_eval
  intro i
  rw [field,mkDerivation_X,eval_X]
  rfl

theorem field_stable [FiniteDimensional ℂ V] (q : Module.End ℂ V) :
    Jacobian.Stable (rankIdeal Set.univ xs) (field q) := by
  intro p hp T _ ht
  exact (congrFun ((field_jet q T).ext (jet_direction _ _)) p).trans (orbital ht q hp)

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
