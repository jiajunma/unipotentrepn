import CombUnipotent.Annihilator.Characters
import CombUnipotent.Annihilator.Cutoff

/-!
# Regular evaluation and all-point annihilator cutoffs

Work with the full stabilizer of the lattice coset and ambient Weyl
characters. Only the regular point is required to be free.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall RealTorus.Coherent Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {M : I → Fibre D.U}

namespace Flag.Roots.Lattice
variable (Q : R.Lattice) (lam : B.Weight)

/-- The sum of positive roots belongs to every allowed lattice. -/
def direction : Q.Q :=
  ⟨∑ α ∈ R.positive, α,Q.roots (AddSubgroup.sum_mem _ fun _ h ↦
    AddSubgroup.subset_closure h)⟩

theorem ray (h : RootGeometry R) : (Q.weights lam).Ray Q.direction := by
  intro w hw
  let x := (Q.weights lam).lin w Q.direction - Q.direction
  have hx : x.val ≠ 0 := by
    intro he
    apply hw
    apply h.free _ h.regular
    exact sub_eq_zero.mp he
  intro m n e
  have he : (m : ℂ) • x.val = (n : ℂ) • x.val := by
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    exact congrArg Subtype.val e
  exact Nat.cast_injective (R := ℂ) (smul_left_injective ℂ hx he)

theorem free (h : RootGeometry R) {q : Q.Q} (reg : R.RegularWeight (lam + q.val)) :
    Function.Injective fun w ↦ (Q.action lam).act w q := by
  intro u v e
  apply Subtype.ext
  apply h.free _ reg
  change u.val.val (lam + q.val) = v.val.val (lam + q.val)
  exact (Q.shift lam u q).symm.trans ((congrArg (fun p : Q.Q ↦ lam + p.val) e).trans
    (Q.shift lam v q))

theorem regular (h : RootGeometry R) :
    ∃ q : Q.Q, R.RegularWeight (lam + q.val) ∧ R.DominantWeight (lam + q.val) := by
  obtain ⟨q,hq,hreg,hdom⟩ := h.dominant lam
  exact ⟨⟨q,Q.roots hq⟩,hreg,hdom⟩

end Flag.Roots.Lattice

theorem weightSum_apply {L U : Type} [AddCommGroup U] [Module ℂ U] (s : Multiset L) (f : L → U) :
    (irrBasis L).constr ℂ f (weightSum s) = (s.map f).sum := by
  simp [weightSum,map_multiset_sum]

namespace Products
variable (P : Products T M) (c : Central R) (lam : B.Weight)

/-- Invariance for the actual action (3.1) on the coset. -/
theorem invariant (hc : CentreOrbits R) (ht : InvariantCharacters T) :
    (P.system c.χ lam).Invariant (Q.action lam) where
  block g q := by
    change block M (c.χ _) = block M (c.χ _)
    rw [Q.shift lam g,← (hc _ _ _).mpr ⟨g.val,rfl⟩]
  weights g f := ht g.val f

variable (w : (P.system c.χ lam).Invariant (Q.action lam))

def centralProjection (hc : CentreOrbits R) (live : ∀ i, Nontrivial (M i).V) (q : Q.Q) :
    BlockProjection (chart w) q where
  pr := project M (c.χ (lam+q.val))
  keep := project_keep M _
  kill p hp := project_kill M _ live fun e ↦ by
    obtain ⟨u,hu⟩ := (Q.shift_iff lam c hc q p).mp e
    exact hp u hu.symm

/-- Apply an equality of virtual characters to an arbitrary test function. -/
theorem virtual [Fintype R.weyl] (ho : OrbitCharacters T) (δ : Q.Q) :
    Nonempty (Virtual (chart w) ((Q.weights lam).orbit δ)) := by
  obtain ⟨n,F,a,h⟩ := ho δ
  refine ⟨⟨n,F,a,fun f ↦ ?_⟩⟩
  have hc := h ((Q.weights lam).orbit δ) (fun β ↦ by
    simp only [Weights.orbit,Finset.mem_image,Finset.mem_univ,true_and]; rfl)
  have he := congrArg ((irrBasis Q.Q).constr ℂ f) hc
  simp only [map_sum,map_smul,weightSum_apply,Basis.constr_basis] at he
  exact he

def shifts [Fintype R.weyl] (h : RootGeometry R) (hc : CentreOrbits R)
    (ho : OrbitCharacters T) (live : ∀ i, Nontrivial (M i).V) :
    Shifts (chart w) (Q.weights lam) where
  d := Q.direction
  ray := Q.ray lam h
  orbit δ := (P.virtual c lam w ho δ).some
  projection := P.centralProjection c lam w hc live

def coefficients : Coefficients D.pbw (chart w) I where
  irr := irrBasis I
  moduleAt := M
  product := P.obj
  tensor := P.finiteTensor
  factors := P.factors
  series := P.series
  formula := P.tensor_irr

theorem diagonal [Fintype R.weyl] (h : RootGeometry R) (hc : CentreOrbits R)
    (ho : OrbitCharacters T) (live : ∀ i, Nontrivial (M i).V) :
    (P.coefficients c lam w).Diagonal (P.shifts c lam w h hc ho live) := by
  intro q j
  change project M _ (irrBasis I j) = 0 ∨ project M _ (irrBasis I j) = irrBasis I j
  rw [project_apply]
  split <;> simp

/-- Injectivity in Counting 4.1 and its highest weight analogue. -/
theorem injective (h : RootGeometry R) (hc : CentreOrbits R)
    (ht : InvariantCharacters T) (ho : OrbitCharacters T)
    (live : ∀ i, Nontrivial (M i).V) (q : Q.Q) (reg : R.RegularWeight (lam+q.val)) :
    Function.Injective ((P.system c.χ lam).evaluation q) := by
  have := h.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let A := P.shifts c lam (P.invariant c lam hc ht) h hc ho live
  exact fun _ _ e ↦ A.injective (Q.free lam h reg) (congrArg Subtype.val e)

end Products

end BMSZ.Counting.Continuation.AV
