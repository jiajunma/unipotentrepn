import CombUnipotent.Analysis.SchwartzCoordinates

/-! # Unitarity, the vacuum line and Heisenberg translations in the tensor model -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open BMSZ.Analysis.Heisenberg.Fourier
open scoped InnerProductSpace
variable {l m n : ℕ}
variable (A : Orth l m n)

theorem coordinates_volume : MeasurePreserving (coordinates A) := by
  have h : MeasurePreserving (forget n).symm :=
    MeasurePreserving.symm (forget n).toHomeomorph.toMeasurableEquiv (volume_forget n)
  exact ((volume_forget l).prod (volume_forget m)).comp
    ((WithLp.volume_preserving_ofLp _ _).comp (A.measurePreserving.comp h))

theorem coordinates_integral (f : Coord l → ℂ) (g : Coord m → ℂ) :
    (∫ x, f (coordinates A x).1 * g (coordinates A x).2) = (∫ x, f x) * ∫ y, g y := by
  rw [(coordinates_volume A).integral_comp
    (coordinates A).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun t ↦ f t.1 * g t.2),Measure.volume_eq_prod,integral_prod_mul]

theorem identify_pair (f u : Model l) (g v : Model m) :
    pairing (identify A (pureTensor f g)) (identify A (pureTensor u v)) =
      pairing f u * pairing g v := by
  unfold pairing
  rw [← coordinates_integral A]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [identify_apply,star_mul]
  ring

theorem identify_norm (f : Model l) (g : Model m) :
    ‖wave (identify A (pureTensor f g))‖ = ‖wave f‖ * ‖wave g‖ := by
  have he := identify_pair A f f g g
  simp only [pairing_wave,inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  exact he

theorem identify_vacuum :
    identify A (pureTensor (Vacuum.vector l) (Vacuum.vector m)) = Vacuum.vector n := by
  ext x
  have he : Vacuum.exponent x = Vacuum.exponent (coordinates A x).1 +
      Vacuum.exponent (coordinates A x).2 := by
    have hp := dot_split A x x
    simp only [dot,← sq] at hp
    unfold Vacuum.exponent
    rw [hp]
    ring
  have hd : Vacuum.normal n = Vacuum.normal l * Vacuum.normal m := by
    unfold Vacuum.normal
    rw [count A,pow_add]
  rw [identify_apply,Vacuum.vector_apply,Vacuum.vector_apply,Vacuum.vector_apply,
    he,hd,exp_add,← Complex.ofReal_mul]
  congr 1
  ring

def first (a : Point n) : Point l :=
  ⟨(coordinates A a.q).1,(coordinates A a.p).1,a.z⟩

def last (a : Point n) : Point m :=
  ⟨(coordinates A a.q).2,(coordinates A a.p).2,0⟩

theorem phase_split (a : Point n) (x : Coord n) :
    phase a x = phase (first A a) (coordinates A x).1 +
      phase (last A a) (coordinates A x).2 := by
  rw [phase,dot_split A,dot_split A a.p a.q]
  simp only [phase,first,last]
  ring

theorem identify_rho (a : Point n) (u : Model l) (v : Model m) :
    rho a (identify A (pureTensor u v)) =
      identify A (pureTensor (rho (first A a) u) (rho (last A a) v)) := by
  ext x
  rw [rho_apply,identify_apply,identify_apply,rho_apply,rho_apply,phase_split,chi_add]
  simp only [map_add,map_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    first,last]
  ring

end BMSZ.Analysis.Heisenberg.Kernel
