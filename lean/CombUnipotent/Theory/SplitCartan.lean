import CombUnipotent.CountingProof.BlockSignsInduction

/-! # The split Cartan parameter in Counting Proposition 9.3 on the real Weyl quotient -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

/-- The split special orthogonal group in even dimension has type D.
The three other ordinary real cases have all signed permutations. -/
def splitWeyl (s : Kind) (n : ℕ) : Subgroup (SignedPerm (Fin n)) :=
  if s = .D then SignedPerm.even _ else ⊤

theorem split_permutations (s : Kind) (n : ℕ) (e : Equiv.Perm (Fin n)) :
    SignedPerm.permute e ∈ splitWeyl s n := by
  unfold splitWeyl
  split
  · exact SignedPerm.mem_even.mpr (SignedPerm.parity_permute e)
  · trivial

/-- Vogan's map X restricted to the half-integral characters used
in the induction. The group determines the allowed changes of signs. -/
structure SplitX (s : Kind) (n : ℕ) where
  target : Type
  X : Quotient (orbitRel (splitWeyl s n)) → target

namespace SplitX
variable {s : Kind} {n : ℕ} {xs : DualPart}

def Vogan (M : SplitX s n) := Function.Injective M.X

def parameter (h : DualOrbit xs (root s)) := finiteP h (splitWeyl s (nb xs s))

theorem parameter_injective (h : DualOrbit xs (root s)) :
    Function.Injective (parameter h) := finiteP_injective _ _

theorem order_free (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (e : Coords (bad xs s).get ≃ Fin (nb xs s)) :
    parameter h a = orbit (splitWeyl s (nb xs s)) (BlockSigns.parameter (labels h a) e) := by
  apply (finiteP_eq_iff h (split_permutations s _) (n := (bad xs s).get)
    (fun j ↦ (h.gl _ (List.get_mem _ j)).1) a (labels h a) e).mpr
  exact fun _ _ ↦ rfl

end SplitX

end BMSZ.Theory
