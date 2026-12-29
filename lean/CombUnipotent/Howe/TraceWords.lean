import CombUnipotent.Howe.TraceCoordinates

/-!
# Ordered trace operators and their symbols

A word keeps the order of the differential operators. Replacing
each letter by a commuting scalar produces the trace of a power
of the corresponding trace-dual matrix.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {ι : Type} [Fintype ι]

section Words
variable {D : Type} [Monoid D]

def letters (f : ι → D) : (m : ℕ) → (Fin m → ι) → D
  | 0, _ => 1
  | m+1, i => f (i 0) * letters f m (Fin.tail i)

omit [Fintype ι] in
theorem letters_cons (f : ι → D) {m : ℕ} (i : ι) (w : Fin m → ι) :
    letters f (m+1) (Fin.cons i w) = f i * letters f m w := by
  simp [letters]

theorem ordered_sum {M : Type} [AddCommMonoid M] {m : ℕ}
    (F : (Fin (m+1) → ι) → M) :
    ∑ w, F w = ∑ i, ∑ w : Fin m → ι, F (Fin.cons i w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) ↦ ι)) F,Fintype.sum_prod_type]
  rfl

end Words

section Operator
variable {D : Type} [Ring D] [Algebra ℂ D]

def traceWords (b : ι → Module.End ℂ V) (f : ι → D) (m : ℕ) (Z : Module.End ℂ V) : D :=
  ∑ w : Fin m → ι, trace ℂ V (Z * letters b m w) • letters f m w

theorem traceWords_zero (b : ι → Module.End ℂ V) (f : ι → D) (Z : Module.End ℂ V) :
    traceWords b f 0 Z = trace ℂ V Z • (1 : D) := by
  simp [traceWords,letters]

theorem traceWords_succ (b : ι → Module.End ℂ V) (f : ι → D) (m : ℕ)
    (Z : Module.End ℂ V) :
    traceWords b f (m+1) Z = ∑ i, f i * traceWords b f m (Z * b i) := by
  unfold traceWords
  rw [ordered_sum]
  simp only [letters_cons,mul_sum,mul_smul_comm,mul_assoc]

def orderedTrace (b : ι → Module.End ℂ V) (f : ι → D) (m : ℕ) :
    Module.End ℂ V →ₗ[ℂ] D where
  toFun := traceWords b f m
  map_add' X Y := by simp only [traceWords,add_mul,map_add,add_smul,sum_add_distrib]
  map_smul' t X := by
    simp only [traceWords,smul_mul_assoc,map_smul,mul_smul,smul_sum,RingHom.id_apply,
      smul_eq_mul]

theorem trace_symbol (b : ι → Module.End ℂ V) (ξ : ι → ℂ) (m : ℕ)
    (Z : Module.End ℂ V) :
    traceWords b ξ m Z = trace ℂ V (Z * (∑ i, ξ i • b i) ^ m) := by
  induction m generalizing Z with
  | zero => rw [traceWords_zero,smul_eq_mul,mul_one,pow_zero,mul_one]
  | succ m ih =>
    rw [traceWords_succ,pow_succ',← mul_assoc,mul_sum,sum_mul,map_sum]
    apply sum_congr rfl
    intro i _
    rw [ih,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]

end Operator

end BMSZ.Howe.Scale
