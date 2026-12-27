import CombUnipotent.Analysis.HeisenbergInfinitesimal
import CombUnipotent.Analysis.HeisenbergHilbert

/-!
# The one-dimensional common kernel in Lemma 6.1

This is a characterization on the full Schwartz space in every dimension.
The common kernel is taken over the coordinate basis of the annihilation
polarization. No invariance or finite-dimensionality of that kernel is assumed.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Finset Vacuum

variable {l : ℕ}

theorem vacuum_killed (v : Coord l) : annihilator v (vector l) = 0 := by
  ext x
  rw [annihilator_apply,vector_derivative]
  simp

theorem killed_iff (v : Coord l) (u : Model l) :
    annihilator v u = 0 ↔ ∀ x, fderiv ℝ u x v = -(dot v x : ℂ) * u x := by
  have hs : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  constructor
  · intro h x
    have hx : annihilator v u x = 0 := by rw [h]; rfl
    rw [annihilator_apply,mul_eq_zero] at hx
    exact (eq_neg_of_add_eq_zero_left (hx.resolve_left hs)).trans (neg_mul _ _).symm
  · intro h
    ext x
    rw [annihilator_apply,h]
    simp

def axis (i : Fin l) : Coord l := Pi.single i 1

theorem axis_dot (i : Fin l) (x : Coord l) : dot (axis i) x = x i := by
  simp [dot,axis,Pi.single_apply]

theorem frame (u : Model l) (hu : ∀ i, annihilator (axis i) u = 0) :
    ∀ x v, fderiv ℝ u x v = -(dot v x : ℂ) * u x := by
  intro x v
  have h (i : Fin l) : fderiv ℝ u x (Pi.single i (v i)) = -((v i * x i : ℝ) : ℂ) * u x := by
    have he : Pi.single i (v i) = v i • axis i := by
      ext j
      by_cases hij : j = i <;> simp [axis,hij]
    rw [he,map_smul,(killed_iff _ _).mp (hu i),axis_dot,Complex.real_smul,Complex.ofReal_mul]
    ring
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  simp_rw [h]
  rw [← Finset.sum_mul,Finset.sum_neg_distrib,dot,Complex.ofReal_sum]

theorem kernel_iff (u : Model l) :
    (∀ i, annihilator (axis i) u = 0) ↔ ∃ c : ℂ, u = c • vector l := by
  constructor
  · exact fun h ↦ proportional u (frame u h)
  · rintro ⟨c,rfl⟩ i
    rw [map_smul,vacuum_killed,smul_zero]

def vacuumLine (l : ℕ) : Submodule ℂ (Model l) :=
  ⨅ i : Fin l, (annihilator (axis i)).ker

theorem vacuumLine_eq (l : ℕ) :
    vacuumLine l = Submodule.span ℂ ({vector l} : Set (Model l)) := by
  ext u
  simp only [vacuumLine,Submodule.mem_iInf,LinearMap.mem_ker,
    Submodule.mem_span_singleton]
  exact (kernel_iff u).trans (by simp only [eq_comm])

theorem vacuumLine_finrank (l : ℕ) : Module.finrank ℂ (vacuumLine l) = 1 := by
  rw [vacuumLine_eq]
  exact finrank_span_singleton (vector_nonzero l)

theorem unique_phase (u : Model l) (hu : u ∈ vacuumLine l) (hn : ‖wave u‖ = 1) :
    ∃! c : ℂ, ‖c‖ = 1 ∧ u = c • vector l := by
  rw [vacuumLine_eq,Submodule.mem_span_singleton] at hu
  obtain ⟨c,rfl⟩ := hu
  rw [map_smul,norm_smul,wave_unit,mul_one] at hn
  refine ⟨c,⟨hn,rfl⟩,?_⟩
  intro a ha
  exact (smul_left_injective ℂ (vector_nonzero l) ha.2).symm

end BMSZ.Analysis.Heisenberg
