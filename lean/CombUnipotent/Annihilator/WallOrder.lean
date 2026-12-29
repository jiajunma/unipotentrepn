import CombUnipotent.Annihilator.Representative

/-!
# The left order at arbitrary dominant parameters

The unit ideal belongs to the zero specialization. Passing through a
vertex with this ideal forces all subsequent specializations to vanish.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Relation BMSZ.Theory.Annihilator
open scoped Classical

theorem span_reach {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (b : Basis I ℂ V) (i j : I) :
    basal b {k | reach ρ b j k} ≤ basal b {k | reach ρ b i k} ↔ reach ρ b i j := by
  constructor
  · intro h
    exact (in_basal b _ _).mp (h (basic b (i := j) ReflTransGen.refl)) j (by simp)
  · intro h
    exact Submodule.span_mono (Set.image_mono fun _ e ↦ h.trans e)

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
  [U : BMSZ.LocalAssumptions.Twisting Z]

/-- Counting 3.18 on a representative, using the root test of 3.13. -/
def wallIdeal (q : Q.Q) (u : R.weyl) : TwoSidedIdeal D.U :=
  if Disjoint (R.descents lam u) (Q.wall lam q : Set _) then Z.ideal (lam+q.val) u else ⊤

omit A H U in
theorem ideal_ne_top (ν : B.Weight) (u : R.weyl) : Z.ideal ν u ≠ ⊤ := by
  intro h
  let M := Y.obj (Z.label (u.val ν))
  have := (Y.simple (Z.label (u.val ν))).1
  obtain ⟨x,hx⟩ := exists_ne (0 : M.V)
  have h1 : (1 : D.U) ∈ M.ann := by change (1 : D.U) ∈ Z.ideal ν u; rw [h]; trivial
  exact hx (by simpa using mem.mp h1 x)

omit A H W U in
theorem wall_live (q : Q.Q) (u : R.weyl) :
    Z.wallIdeal lam q u ≠ ⊤ ↔ Disjoint (R.descents lam u) (Q.wall lam q : Set _) := by
  unfold wallIdeal
  split
  · next h => exact iff_of_true (Z.ideal_ne_top _ _) h
  · next h => exact iff_of_false (not_not.mpr rfl) h

omit U in
include W H in
theorem wall_test (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u : R.weyl)
    (J : TwoSidedIdeal D.U) :
    J ≤ Z.wallIdeal lam q u ↔
      (Z.irreducible P c lam u).val q ∈ basal (irrBasis I) {i | J ≤ (Y.obj i).ann} := by
  rw [Z.lemma_3_15 P c lam q hd,wallIdeal]
  split
  · exact ⟨fun h ↦ basic _ h,fun h ↦ (in_basal _ _ _).mp h (Z.label (u.val (lam+q.val)))
      (by simp [simple])⟩
  · exact iff_of_true le_top (Submodule.zero_mem _)

variable [E : BMSZ.LocalAssumptions.RootImages R]

include W H U in
theorem wall_edge (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (he : edge (V := Coh (P.system c.χ lam))
      (Z.basis P c lam).action (Z.irreducible P c lam) u v) :
    Z.wallIdeal lam q u ≤ Z.wallIdeal lam q v := by
  obtain ⟨g,hg⟩ := he
  conv_rhs => unfold wallIdeal
  split
  · next hv =>
    let J := Z.wallIdeal lam q u
    let x := Z.irreducible P c lam u
    let y := (Z.basis P c lam).action g x
    have hy := Z.ideal_stable P c lam q J g x ((Z.wall_test P c lam q hd u J).mp le_rfl)
    have hc : Z.read P c lam q v y ≠ 0 := by
      rw [Z.atWall_coord P c lam q hd v hv]
      exact hg
    exact (in_basal (irrBasis I) _ _).mp hy (Z.label (v.val (lam+q.val))) hc
  · exact le_top

include W H U in
theorem wall_le (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (he : reach (V := Coh (P.system c.χ lam))
      (Z.basis P c lam).action (Z.irreducible P c lam) u v) :
    Z.wallIdeal lam q u ≤ Z.wallIdeal lam q v := by
  induction he with
  | refl => exact le_rfl
  | tail _ e h => exact h.trans (Z.wall_edge P c lam q hd _ _ e)

include W H U in
/-- The implication from spans to ideals in 3.19, including the wall. -/
theorem span_to_ideal (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (h : Z.leftSpan P c lam v ≤ Z.leftSpan P c lam u) :
    Z.wallIdeal lam q u ≤ Z.wallIdeal lam q v := by
  rw [leftSpan,leftSpan,span_reach] at h
  exact Z.wall_le P c lam q hd u v h

include W H U in
/-- In particular the ideal is independent of the representative in 3.17. -/
theorem wall_ann (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (h : v ∈ Z.leftCell P c lam u) :
    Z.wallIdeal lam q u = Z.wallIdeal lam q v :=
  le_antisymm (Z.wall_le P c lam q hd _ _ h.1) (Z.wall_le P c lam q hd _ _ h.2)

include W H U in
theorem survives_cell (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (h : v ∈ Z.leftCell P c lam u) :
    Disjoint (R.descents lam u) (Q.wall lam q : Set _) ↔
      Disjoint (R.descents lam v) (Q.wall lam q : Set _) := by
  rw [← Z.wall_live,← Z.wall_live,Z.wall_ann P c lam q hd u v h]

include W H U P in
theorem integral_live
    [D₀ : BMSZ.LocalAssumptions.Duflo Z] [N : BMSZ.LocalAssumptions.VermaNumbers Z]
    (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (J : TwoSidedIdeal D.U)
    (h : PrimitiveAt (c.χ (lam+q.val)) J) :
    ∃ u : R.integralGroup lam, Disjoint (R.descents lam u.val) (Q.wall lam q : Set _) ∧
      Z.ideal (lam+q.val) u.val = J := by
  obtain ⟨w,hw,rfl⟩ := (Z.primitive_iff_live c lam q hd J).mp h
  obtain ⟨u,hu⟩ := Z.integral_cell P c lam w
  have hs := (Z.survives_cell P c lam q hd _ _ hu).mpr hw
  refine ⟨u,hs,?_⟩
  simpa only [wallIdeal,ite_eq_left hs,ite_eq_left hw] using Z.wall_ann P c lam q hd _ _ hu


end Standards
end BMSZ.Counting.Continuation.AV
