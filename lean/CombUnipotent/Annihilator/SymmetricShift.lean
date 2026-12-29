import CombUnipotent.Annihilator.HighMatrix

/-!
# Regular transport by the dominant column

Between two regular parameters separation is symmetric. In one
direction only the regularity of the input is needed.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

namespace Weights
variable {G H L : Type} [Group G] [Group H] [AddCommGroup L]
    {A : Coset G L} (B : Weights A H) {q p : L}

theorem reciprocal (h : B.Separates q p) (hq : Function.Injective fun g ↦ A.act g q) :
    B.Separates p q := by
  intro u v w he
  have hu : A.act u⁻¹ q = A.act v⁻¹ q := by
    apply h _ _ (B.incl v⁻¹ * w * B.incl u)
    rw [B.mul,B.agree,move,← A.mul,mul_inv_cancel,A.one,B.mul,
      ← neg_sub (A.act u p),map_neg,he,map_neg,B.agree,move,
      ← A.mul,inv_mul_cancel,A.one,neg_sub]
  rw [inv_injective (hq hu)]

end Weights

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I J : Type} {Y : HighestLabels B I}

/-- The two inputs can have different central characters. -/
theorem Flag.Roots.Lattice.auxiliary_two (Q : R.Lattice) (lam : B.Weight)
    (h : RootGeometry R) (q r : Q.Q) :
    ∃ p : Q.Q, R.RegularWeight (lam+p.val) ∧ R.DominantWeight (lam+p.val) ∧
      (Q.weights lam).Separates q p ∧ (Q.weights lam).Separates r p := by
  have := h.finite
  obtain ⟨x,hx,hxd⟩ := Q.regular lam h
  obtain ⟨d,hd,hr⟩ := Q.regular 0 h
  rw [zero_add] at hd hr
  obtain ⟨n,hn,hn'⟩ := (Q.weights lam).common q x r d (Q.regular_ray lam h d hd)
  have he := R.dominant_shift hx hxd (Q.integral d.prop) hr n
  rw [add_assoc] at he
  exact ⟨x+n • d,he.1,he.2,hn,hn'⟩

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    [A : BMSZ.LocalAssumptions.RootAndCentre R]
    [Top : BMSZ.LocalAssumptions.VermaTop Z]
    {M : J → Fibre D.U} (U : Products T M)
    {q p : Q.Q} {s : Finset Q.Q}

include Top in
theorem dominant_test [Fintype (Q.stabilizer lam)] (hs : Points lam q s)
    (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))
    (x : Coh (U.system c.χ lam)) :
    Z.testAt c lam (q := q) U (hs.index 1) x = x := by
  rw [testAt,Finset.sum_eq_single 1]
  · simp only [pointLabel,Points.index,(Q.action lam).one,Top.top _ hr hd,
      ite_true,Nat.cast_one,one_smul,map_one,one_apply_eq_self]
  · intro g _ hg
    have hn : lam + ((Q.action lam).act g q).val ≠ lam + q.val := by
      intro e
      apply hg
      apply Q.free lam R.root_geometry hr
      simp only [(Q.action lam).one]
      exact Subtype.ext (add_left_cancel e)
    simp only [pointLabel,Points.index,(Q.action lam).one,Top.top _ hr hd,
      ite_eq_right hn,Nat.cast_zero,zero_smul]
  · simp

variable [C : BMSZ.LocalAssumptions.FiniteCharacters T]
    [H : BMSZ.LocalAssumptions.HighestCharacters Z]
    [N : BMSZ.LocalAssumptions.VermaNumbers Z]

include Top H C N in
theorem dominant_value (hs : Points lam q s) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (sep : (Q.weights lam).Separates q p) {E : s → MatrixLift D.U}
    (split : Z.Splits P c lam q p s E U)
    (live : ∀ j, Nontrivial (M j).V) (j : J)
    (hj : Generalized (c.χ (lam+q.val)) (M j)) (x : Coh (U.system c.χ lam))
    (hx : x.val q = irrBasis J j) :
    Nonempty ((E (hs.index 1)).Value (M j) M (irrBasis J) (x.val p)) := by
  have := R.root_geometry.finite
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  have ht := Z.projective_value P c lam hs U hp hdp sep split live j hj x hx (hs.index 1)
  rwa [Z.dominant_test c lam U hs hr hd] at ht

end Standards
end BMSZ.Counting.Continuation.AV
