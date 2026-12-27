import CombUnipotent.Analysis.IntegralPolarCovariant

/-! # Finite polynomial expressions in possibly infinite-dimensional spaces -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

inductive Expression : ((ι → ℂ) → M) → Prop
  | pure (p : MvPolynomial ι ℂ) (m : M) : Expression (fun z ↦ eval z p • m)
  | add {f g} : Expression f → Expression g → Expression (fun z ↦ f z + g z)

def Scalar (f : (ι → ℂ) → ℂ) := ∃ p : MvPolynomial ι ℂ, ∀ z, eval z p = f z

namespace Scalar
variable {f g : (ι → ℂ) → ℂ}

theorem const (c : ℂ) : Scalar (fun _ : ι → ℂ ↦ c) := ⟨C c,fun _ ↦ eval_C _⟩
theorem coord (i : ι) : Scalar (fun z : ι → ℂ ↦ z i) := ⟨X i,fun _ ↦ eval_X _⟩

theorem add (hf : Scalar f) (hg : Scalar g) : Scalar (fun z ↦ f z + g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun z ↦ by rw [map_add,hp,hq]⟩

theorem mul (hf : Scalar f) (hg : Scalar g) : Scalar (fun z ↦ f z * g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun z ↦ by rw [map_mul,hp,hq]⟩

theorem sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℂ) → ℂ}
    (hf : ∀ i, Scalar (f i)) : Scalar (fun z ↦ ∑ i ∈ s, f i z) := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i,fun z ↦ by rw [map_sum]; simp only [hp]⟩

theorem prod {κ : Type*} (s : Finset κ) {f : κ → (ι → ℂ) → ℂ}
    (hf : ∀ i, Scalar (f i)) : Scalar (fun z ↦ ∏ i ∈ s, f i z) := by
  choose p hp using hf
  exact ⟨∏ i ∈ s, p i,fun z ↦ by rw [map_prod]; simp only [hp]⟩

theorem det {κ : Type*} [Fintype κ] [DecidableEq κ] {F : (ι → ℂ) → Matrix κ κ ℂ}
    (hf : ∀ i j, Scalar (fun z ↦ F z i j)) : Scalar (fun z ↦ (F z).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ
  exact (const _).mul (prod _ (fun i ↦ hf (σ i) i))

end Scalar

namespace Expression

variable {f g : (ι → ℂ) → M}

theorem constant (x : M) : Expression (fun _ : ι → ℂ ↦ x) := by
  simpa using (pure (1 : MvPolynomial ι ℂ) x)

theorem post (hf : Expression f) (a : M →ₗ[ℂ] N) : Expression (fun z ↦ a (f z)) := by
  induction hf with
  | pure p m => simp only [map_smul]; exact pure p _
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

theorem profile (hf : Expression f) (a : Module.Dual ℂ M) : Scalar (fun z ↦ a (f z)) := by
  induction hf with
  | pure p m => exact ⟨p * C (a m),fun z ↦ by simp only [map_mul,eval_C,map_smul,smul_eq_mul]⟩
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

theorem smul {u : (ι → ℂ) → ℂ} (hu : Scalar u) (hf : Expression f) :
    Expression (fun z ↦ u z • f z) := by
  obtain ⟨p,hp⟩ := hu
  induction hf with
  | pure q m => simp only [← hp,smul_smul]; simpa only [map_mul] using pure (p*q) m
  | add _ _ ih ig => simp only [smul_add]; exact ih.add ig

theorem sub (hf : Expression f) (hg : Expression g) : Expression (fun z ↦ f z - g z) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (smul (Scalar.const (-1)) hg)

theorem pair {g : (ι → ℂ) → N} (a : M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hf : Expression f) (hg : Expression g) : Expression (fun z ↦ a (f z) (g z)) := by
  induction hf with
  | pure p m =>
    simp only [map_smul,LinearMap.smul_apply]
    exact smul ⟨p,fun _ ↦ rfl⟩ (hg.post _)
  | add _ _ ih ig => simp only [map_add,LinearMap.add_apply]; exact ih.add ig

theorem sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℂ) → M}
    (hf : ∀ i, Expression (f i)) : Expression (fun z ↦ ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant (ι := ι) (0:M)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

theorem basis {κ : Type*} [Fintype κ] (b : Basis κ ℂ M)
    (hf : ∀ i, Scalar (fun z ↦ b.repr (f z) i)) : Expression f := by
  have hh : Expression (fun z ↦ ∑ i, b.repr (f z) i • b i) := by
    apply sum
    intro i
    exact smul (hf i) (constant _)
  simpa only [b.sum_repr] using hh

theorem linear [Fintype ι] (a : (ι → ℂ) →ₗ[ℂ] M) : Expression (fun z ↦ a z) :=
  (basis (f := id) (Pi.basisFun ℂ ι) (fun i ↦ by simp only [Pi.basisFun_repr]; exact Scalar.coord i)).post a

theorem comp {f : (ι → ℂ) → (M →ₗ[ℂ] N)} {g : (ι → ℂ) → (N →ₗ[ℂ] P)}
    (hg : Expression g) (hf : Expression f) : Expression (fun z ↦ (g z).comp (f z)) :=
  pair (LinearMap.llcomp ℂ M N P) hg hf

end Expression

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
