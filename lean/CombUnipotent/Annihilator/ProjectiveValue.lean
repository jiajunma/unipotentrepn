import CombUnipotent.Annihilator.TopTensor
import CombUnipotent.Annihilator.Auxiliary

/-!
# The projective summand read from the continuation representation

Separate the weights at one auxiliary regular dominant output. Cancellation
determines all the summand classes, including for the real category.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

theorem combine_projected {F S G J : Type} [Fintype S] [Fintype G]
    (w n : F → S → ℂ) (d : S → S → ℂ)
    (rank : ∀ f z, w f z = ∑ y, n f y * d z y)
    (i : G → S) (v : G → KGroup J) (f : F) :
    ∑ g, w f (i g) • v g = ∑ y, n f y • (∑ g, d (i g) y • v g) := by
  simp_rw [rank,Finset.sum_smul,mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I J : Type} {Y : HighestLabels B I} {M : J → Fibre D.U}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    [A : BMSZ.LocalAssumptions.RootAndCentre R] [Fintype (Q.stabilizer lam)]
    {q p : Q.Q} {s : Finset Q.Q} (hs : Points lam q s) (U : Products T M)

/-- Use the full stabilizer for continuation, with one column indexed
by a distinct point in the input orbit. -/
def testAt (y : s) (x : Coh (U.system c.χ lam)) : Coh (U.system c.χ lam) :=
  ∑ g : Q.stabilizer lam,
    ((Z.factors (lam+((Q.action lam).act g q).val)).count (Z.pointLabel lam y) : ℂ) •
      RealTorus.Coherent.System.continuation (U.invariant c lam A.centre.2
        T.invariantCharacters) g x

theorem testAt_val (y : s) (x : Coh (U.system c.χ lam)) (p : Q.Q) :
    (Z.testAt c lam (q := q) U y x).val p =
      ∑ g : Q.stabilizer lam,
        ((Z.factors (lam+((Q.action lam).act g q).val)).count (Z.pointLabel lam y) : ℂ) •
          x.val ((Q.action lam).act g⁻¹ p) := by
  let ev : Coh (U.system c.χ lam) →ₗ[ℂ] KGroup J :=
    (chart (U.invariant c lam A.centre.2 T.invariantCharacters)).value p
  change ev _ = _
  rw [testAt,map_sum]
  simp_rw [map_smul]
  rfl

variable [C : BMSZ.LocalAssumptions.FiniteCharacters T]
    [H : BMSZ.LocalAssumptions.HighestCharacters Z]
    [N : BMSZ.LocalAssumptions.VermaNumbers Z]
    [Etop : BMSZ.LocalAssumptions.VermaTop Z]

include C H N Etop hs in
/-- The same test on any compatible family computes the class of the
image of the same matrix on its value at the input. -/
theorem projective_value (hr : R.RegularWeight (lam+p.val))
    (hd : R.DominantWeight (lam+p.val)) (sep : (Q.weights lam).Separates q p)
    {E : s → MatrixLift D.U} (split : Z.Splits P c lam q p s E U)
    (live : ∀ j, Nontrivial (M j).V) (j : J)
    (hj : Generalized (c.χ (lam+q.val)) (M j)) (x : Coh (U.system c.χ lam))
    (hx : x.val q = irrBasis J j) (y : s) :
    Nonempty ((E y).Value (M j) M (irrBasis J) ((Z.testAt c lam (q := q) U y x).val p)) := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨a,ha,he⟩ := split j hj
  let w (f : T.F) (z : s) : ℂ := ((T.weights f).count (p-z.val) : ℂ)
  let n (f : T.F) (y : s) : ℂ := (Z.multiplicity P (lam+p.val) f (lam+y.val.val) : ℂ)
  let d (z y : s) : ℂ := ((Z.factors (lam+z.val.val)).count (Z.pointLabel lam y) : ℂ)
  let i : Q.stabilizer lam → s := hs.index
  let v := fun g : Q.stabilizer lam ↦ x.val ((Q.action lam).act g⁻¹ p)
  have col : ∀ f z, w f z = ∑ y, n f y * d z y := Z.tensor_column P c lam hs p hr hd
  have b : a = fun y ↦ ∑ g, d (i g) y • v g := by
    apply cancel_classes w n d (hs.separate_rows C.orbits sep) col
    intro f
    change ∑ y : s, (Z.multiplicity P (lam+p.val) f (lam+y.val.val) : ℂ) • a y = _
    rw [← he,← hx,U.project_tensor c lam R.root_geometry A.centre.2 live q p hr f x]
    exact combine_projected w n d col i v f
  rw [Z.testAt_val]
  have hh := ha y
  rw [b] at hh
  exact hh

end Standards
end BMSZ.Counting.Continuation.AV
