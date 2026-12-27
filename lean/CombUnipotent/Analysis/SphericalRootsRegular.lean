import CombUnipotent.Analysis.SphericalRootsCollapse

/-! # Regularity of the root string follows from the opposite-cell identity -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory Filter Topology Bruhat

variable {R : Signature} {n : ℕ} {o : Order R n}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K M L : Subgroup G} {C : Triangular.Chart B (w o)}

structure Letter (C : Triangular.Chart B (w o)) (K : Subgroup G) where
  factor : Factor C K
  slice : Slice factor

variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace B]
    (D : ANCoordinates B K)

def letters (ps : List (Letter C K)) : List (Root (seed o D C)) :=
  ps.map (fun p ↦ p.slice.step D)

def ContractingWord (ps : List (Letter C K)) (t : Coord R.rank) : Prop :=
  ∀ x y, Contracts C t (Word.eval (letters D ps) x * (Word.eval (letters D ps) y)⁻¹)

theorem read_letter (p : Letter C K) (ps : List (Letter C K))
    (x : Coord (Word.dim (letters D ps))) (z : Shell.Space p.factor.root.m p.factor.root.n) :
    Word.eval (letters D (p::ps)) ((Word.partition (Word.dim (letters D ps)) p.factor.root.m p.factor.root.n).symm (x,z)) =
      (p.factor.w : G) * p.factor.u z * Word.eval (letters D ps) x := by
  let q := Word.partition (Word.dim (letters D ps)) p.factor.root.m p.factor.root.n
  let f := fun y : Coord (Word.dim (letters D ps)) × Shell.Space p.factor.root.m p.factor.root.n ↦
    (p.factor.w : G) * p.factor.u y.2 * Word.eval (letters D ps) y.1
  exact congrArg f (q.apply_symm_apply (x,z))

theorem read_zero (p : Letter C K) (ps : List (Letter C K))
    (x : Coord (Word.dim (letters D ps))) :
    Word.eval (letters D (p::ps)) ((Word.partition (Word.dim (letters D ps)) p.factor.root.m p.factor.root.n).symm
      (x,(0 : Shell.Space p.factor.root.m p.factor.root.n))) =
      (p.factor.w : G) * Word.eval (letters D ps) x := by
  rw [read_letter,p.factor.zero,Subgroup.coe_one,mul_one]

theorem head_contracts {p : Letter C K} {ps : List (Letter C K)} {t : Coord R.rank}
    (h : ContractingWord D (p::ps) t) (z : Shell.Space p.factor.root.m p.factor.root.n) :
    Contracts C t ((p.factor.w : G) * p.factor.u z * (p.factor.w : G)⁻¹) := by
  let q := Word.partition (Word.dim (letters D ps)) p.factor.root.m p.factor.root.n
  have he := h (q.symm (0,z)) (q.symm (0,0))
  unfold q at he
  rw [read_zero D p ps 0,read_letter D p ps 0 z,mul_inv_rev,mul_assoc,mul_inv_cancel_left] at he
  exact he

theorem tail_contracts {p : Letter C K} {ps : List (Letter C K)} {t : Coord R.rank}
    (h : ContractingWord D (p::ps) t) : ContractingWord D ps (p.factor.root.reflect t) := by
  intro x y
  let q := Word.partition (Word.dim (letters D ps)) p.factor.root.m p.factor.root.n
  have he := h (q.symm (x,0)) (q.symm (y,0))
  unfold q at he
  rw [read_zero D p ps x,read_zero D p ps y,mul_inv_rev] at he
  apply p.factor.transport
  simpa only [mul_assoc] using he

theorem word_regular (ps : List (Letter C K)) (ξ : Coord R.rank →L[ℝ] ℝ)
    (h : ContractingWord D ps (dual ξ)) : Bruhat.regular ξ (letters D ps) := by
  induction ps generalizing ξ with
  | nil => exact True.intro
  | cons p ps ih =>
    have hh := p.slice.regular D (head_contracts D h)
    refine ⟨hh,ih _ ?_⟩
    change ContractingWord D ps (dual (ξ - (ξ p.factor.root.v) • p.factor.root.α))
    rw [p.factor.root.dual_reflect]
    exact tail_contracts D h

variable {D} {O : Opposite C K M L}

/-- Weyl product identity in real root coordinates, with no reducedness
or regularity premise. -/
structure Expression (D : ANCoordinates B K) (O : Opposite C K M L) where
  factors : List (Letter C K)
  perm : Fin (Word.dim (letters D factors)) ≃ Fin n
  relation : ∀ x, Word.eval (letters D factors) x * (O.longest : G)⁻¹ =
    O.element (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) perm x)

namespace Expression
variable (E : Expression D O)

theorem contracts : ContractingWord D E.factors (height R) := by
  intro x y
  let f := fun x ↦ Word.eval (letters D E.factors) x
  have h (u) : Contracts C (height R) (f u * (O.longest : G)⁻¹) := by
    unfold f
    rw [E.relation]
    exact O.contracts _
  have he := (h x).div (h y)
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at he
  exact he

theorem regular : Bruhat.regular (half R) (letters D E.factors) :=
  word_regular D _ _ (by rw [dual_half]; exact E.contracts)

def word : WordData D O where
  roots := letters D E.factors
  regular := E.regular
  perm := E.perm
  relation := E.relation

end Expression
end BMSZ.Analysis.Positive.ClassicalRoots
