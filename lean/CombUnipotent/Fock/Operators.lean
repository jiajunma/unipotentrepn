import CombUnipotent.Theory.Continuous

/-! # The polynomial oscillator restricted to the middle U(1,1) -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

variable {I J : Type}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Two exponents per copy of the standard Hermitian plane.
I indexes positive copies and J negative copies. -/
abbrev Degrees (I : Type) := I → ℕ × ℕ
abbrev Poly (I J : Type) := Degrees I × Degrees J →₀ ℂ

def mon (x : Degrees I) (u : Degrees J) : Poly I J := Finsupp.single (x,u) 1

def onMonomials (f : Degrees I → Degrees J → V) : Poly I J →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ (Function.uncurry f)

@[simp] theorem on_mon (f : Degrees I → Degrees J → V) (x u) :
    onMonomials f (mon x u) = f x u := by
  rw [onMonomials,mon,Finsupp.linearCombination_single,one_smul]
  rfl

theorem ext_mon {f g : Poly I J →ₗ[ℂ] V}
    (h : ∀ x u, f (mon x u) = g (mon x u)) : f = g := by
  apply Finsupp.lhom_ext'
  rintro ⟨x,u⟩
  apply LinearMap.ext_ring
  exact h x u

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def lower (x : Degrees I) (i : I) : Degrees I :=
  Function.update x i ((x i).1-1,(x i).2-1)

def raise (x : Degrees I) (i : I) : Degrees I :=
  Function.update x i ((x i).1+1,(x i).2+1)

def coeff (x : Degrees I) (i : I) : ℂ := ((x i).1 : ℂ) * (x i).2

/-- The two compact directions, with the second generator negated.
The scalar term is the untwisted oscillator half-trace. -/
def weight (k : ℕ × ℕ → ℕ) (x : Degrees I) (u : Degrees J) : ℂ :=
  (∑ i, (k (x i) : ℂ)) - (∑ j, (k (u j) : ℂ)) +
    ((Fintype.card I : ℂ) - (Fintype.card J : ℂ)) / 2

def torus (k : ℕ × ℕ → ℕ) : Module.End ℂ (Poly I J) :=
  onMonomials fun x u ↦ weight k x u • mon x u

/-- Linear combination of positive-copy contractions and
negative-copy creations. The relative scaling depends on the choice
of Fock variables and the Heisenberg character. -/
def root (a b : ℂ) : Module.End ℂ (Poly I J) :=
  onMonomials fun x u ↦
    a • (∑ i, coeff x i • mon (lower x i) u) +
    b • (∑ j, mon x (raise u j))

/-- A map out of the polynomial module annihilating three
infinitesimal actions. The zero theorem will need only these three. -/
structure Kills (f : Poly I J →ₗ[ℂ] V) (a b : ℂ) : Prop where
  first (p) : f (torus Prod.fst p) = 0
  second (p) : f (torus Prod.snd p) = 0
  lowering (p) : f (root a b p) = 0

end BMSZ.UnitaryFock
