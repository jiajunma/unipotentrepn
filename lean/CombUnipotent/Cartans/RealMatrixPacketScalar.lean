import CombUnipotent.Cartans.RealParameterWeyl

/-! # Generator scalars for coset representatives in imaginary-root coordinates -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (σ : Representation ℂ T.ambient V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

/-- The coefficient for the chosen coset vectors. It is the value of the
imaginary character on a representative change. -/
def scalar (w : T.ambient) (x : T.Space) : ℂ :=
  T.sign x.1 ((T.row x.1).line.factor w x.2)

theorem scalar_one (x : T.Space) : T.scalar 1 x = 1 := by
  unfold scalar
  erw [Line.factor_one, map_one]

theorem scalar_mul (g h : T.ambient) (x : T.Space) :
    T.scalar (g*h) x = T.scalar g (T.shift h x) * T.scalar h x := by
  unfold scalar
  erw [Line.factor_mul, map_mul]
  rfl

theorem scalar_return {w : T.ambient} {x : T.Space} (h : T.shift w x = x) :
    T.scalar w x = (T.row x.1).line.weight x.2 w := by
  apply Eq.symm
  apply Line.weight_fixed
  have hf : (T.row x.1).line.move w x.2 = x.2 := eq_of_heq (Sigma.mk.inj h).2
  have he := (T.row x.1).line.factor_spec w x.2
  rw [hf] at he
  exact he

theorem scalar_base (i : T.C) (k : T.stab i) : T.scalar k.val (T.start i) = T.sign i k :=
  (T.scalar_return (T.shift_base i k)).trans ((T.row i).line.origin_weight k)

def Test (w : T.ambient) : Prop :=
  T.TriangularAt σ b r w ∧ ∀ x, T.leading σ b w x = T.scalar w x

theorem test_one : T.Test σ b r 1 :=
  ⟨T.triangular_one σ b r, fun x ↦ (T.leading_one σ b x).trans (T.scalar_one x).symm⟩

theorem test_mul {g h : T.ambient} (hg : T.Test σ b r g) (hh : T.Test σ b r h) :
    T.Test σ b r (g*h) := by
  refine ⟨T.triangular_mul σ b r hg.1 hh.1, fun x ↦ ?_⟩
  rw [T.scalar_mul, ← hg.2, ← hh.2]
  unfold leading
  rw [T.shift_mul]
  exact T.entry_mul σ b r hg.1 hh.1 (x := x) (z := T.shift g (T.shift h x)) le_rfl

def generatorTests {S : Set T.ambient} (hS : Subgroup.closure S = ⊤)
    (ht : ∀ g ∈ S, T.Test σ b r g) : T.GeneratorRules σ b r where
  steps := S
  generates := hS
  lower g h := (ht g h).1
  tests _ := Set.univ
  covers _ := Subgroup.closure_univ
  diagonal i k _ := by
    have hall := generators_induction hS (T.Test σ b r) ht (T.test_one σ b r)
      (fun _ _ ↦ T.test_mul σ b r) k.val
    have h := hall.2 (T.start i)
    rwa [leading, shift_base, scalar_base] at h

end BMSZ.Counting.Cartans.OrbitTable
