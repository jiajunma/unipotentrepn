import CombUnipotent.Analysis.IntegralFockWeylPaths

/-! # Continuity and real adjoints of the Heisenberg generators -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

variable (D : Adapted C l)

theorem op_continuous (x : E) : Continuous (op D x) := by
  obtain ⟨a,b,rfl⟩ := split_vec D x
  simp only [map_add,map_smul,op_vec]
  exact Continuous.add (generator _ _).continuous
    (continuous_const.smul (generator _ _).continuous)

def opCLM (x : E) : Model l →L[ℂ] Model l := ⟨op D x,op_continuous D x⟩

private theorem infinitesimal_iso (q p : Coord l) (u v : Model l) :
    Heisenberg.pairing (generator q p u) v + Heisenberg.pairing u (generator q p v) = 0 := by
  have hs (a : Model l) := strong_derivative (rayPoint q p) a (generator q p a)
    (rayPoint_deriv _ _ a)
    (strong_rho (rayPoint q p) (by unfold rayPoint; fun_prop)
      (by unfold rayPoint; fun_prop) continuous_const _) 0
  have hz : rayPoint q p 0 = 1 := by simp [rayPoint]; rfl
  have h := HasDerivAt.inner ℂ (hs v) (hs u)
  simp only [unitaryRho_wave,← pairing_wave,rho_unitary,hz,rho_one] at h
  exact h.unique (hasDerivAt_const _ _)

theorem adjoint (x : E) (u v : Model l) :
    Heisenberg.pairing u (op D x v) = -Heisenberg.pairing (op D (C.J x) u) v := by
  have he (a) : Heisenberg.pairing u (op D (D.vec a) v) =
      -Heisenberg.pairing (op D (D.vec a) u) v := by
    rw [op_vec]
    exact eq_neg_of_add_eq_zero_right (infinitesimal_iso _ _ u v)
  obtain ⟨a,b,rfl⟩ := split_vec D x
  simp only [map_add,map_smul,map_smulₛₗ,D.fixed,LinearMap.add_apply,LinearMap.smul_apply,
    Complex.conj_I,pairing_wave,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  simp only [pairing_wave] at he
  rw [he,he]
  ring

variable [FiniteDimensional ℂ E]

def quad (S : Module.End ℂ E) := Quantization.quantize C (op D) S

theorem quad_continuous (S : Module.End ℂ E) : Continuous (quad D S) := by
  change Continuous fun u ↦ quad D S u
  simp only [quad,Quantization.quantize,Quantization.block_apply,
    LinearMap.smul_apply,LinearMap.sum_apply,mul_apply_eq_comp]
  exact (continuous_finsetSum Finset.univ (fun i _ ↦
    (op_continuous D (S ((Quantization.base E) i))).comp
      (op_continuous D (Quantization.mate C i)))).const_smul ((4*I)⁻¹)

def quadCLM (S : Module.End ℂ E) : Model l →L[ℂ] Model l :=
  ⟨quad D S,quad_continuous D S⟩

theorem quad_bracket (hd : C.d = -1) (hs : C.ε = -1) {S : Module.End ℂ E}
    (hS : S ∈ C.g) (x : E) (u : Model l) :
    quad D S (op D x u) - op D x (quad D S u) = op D (S x) u :=
  DFunLike.congr_fun ((ccr D hd).covariance hs hS x) u

def pairCLM (v : Model l) : Model l →L[ℂ] ℂ :=
  (innerSL ℂ (wave v)).comp ⟨wave,wave_cont⟩

theorem pairCLM_apply (u v : Model l) : pairCLM v u = Heisenberg.pairing u v := (pairing_wave u v).symm

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
