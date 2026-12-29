import CombUnipotent.Annihilator.FamilyAV
import CombUnipotent.Annihilator.Coinvariant
import CombUnipotent.Annihilator.RealCategory
import CombUnipotent.Annihilator.Evaluation

/-! # Counting 5.1 on the real coherent continuation space -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {X : RealLabels S J}

namespace Flag.Roots.Lattice
variable (Q : R.Lattice) (lam : B.Weight) (μ : Q.Q)

def wallIn := (Q.integralIn lam).comp (Q.wall lam μ).subtype

/-- The isotropy in the larger coset stabilizer already lies in the
integral subgroup. -/
theorem stabilizes (h : RootGeometry R) :
    Stabilizes (Q.action lam) μ (Q.wallIn lam μ) := by
  intro g
  constructor
  · intro he
    have e := (Q.shift lam g μ).symm.trans (by rw [he])
    have hg : g.val ∈ R.integralGroup lam := by
      rw [← Flag.Roots.integral_eq Q lam μ]
      exact h.root_stabilizer _ _ (by rw [e,sub_self]; exact R.rootLattice.zero_mem)
    exact ⟨⟨⟨g.val,hg⟩,e⟩,Subtype.ext rfl⟩
  · rintro ⟨u,rfl⟩
    apply Subtype.ext
    apply add_left_cancel (a := lam)
    exact (Q.shift lam _ μ).trans u.prop

end Flag.Roots.Lattice

section Basal
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem basal_inf (b : Basis I ℂ V) (s t : Set I) :
    basal b s ⊓ basal b t = basal b (s ∩ t) := by
  ext v
  rw [Submodule.mem_inf,in_basal,in_basal,in_basal]
  exact ⟨fun h i hi ↦ ⟨h.1 i hi,h.2 i hi⟩,
    fun h ↦ ⟨fun i hi ↦ (h i hi).1,fun i hi ↦ (h i hi).2⟩⟩

/-- A basis indexed by precisely the retained simple labels. -/
def basalBasis (b : Basis I ℂ V) (s : Set I) (U : Submodule ℂ V) (he : U = basal b s) :
    Basis s ℂ U :=
  basisIn (V := U) (U := V) b (Function.Embedding.subtype (fun i ↦ i ∈ s))
    (f := U.subtype) (hinj := U.subtype_injective)
    (he := by
      rw [Submodule.range_subtype,he]
      have e : Set.range (Function.Embedding.subtype (fun i ↦ i ∈ s)) = s := by
        ext i
        exact ⟨by rintro ⟨x,rfl⟩; exact x.prop,fun h ↦ ⟨⟨_,h⟩,rfl⟩⟩
      rw [e])

end Basal

namespace RealProducts
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
  (L : Set (Dual ℂ D.L)) (μ : Q.Q)
  [H : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]

abbrev data := U.product.coefficients c lam (U.product.invariant c lam H.centre.2 T.invariantCharacters)

def irreducibles (X : RealLabels S J) (c : Central R) (lam : B.Weight)
    (L : Set (Dual ℂ D.L)) (μ : Q.Q) : Set J :=
  {i | Generalized (c.χ (lam+μ.val)) (X.obj i).M ∧ (X.obj i).RepS L}

/-- The cutoff selects precisely the simple pairs counted in §5. -/
def fibreBasis :
    Basis (irreducibles X c lam L μ) ℂ ((U.data c lam).fibre L μ) :=
  basalBasis (irrBasis J) _ _ (basal_inf _ _ _)

omit C in
theorem mem_retained (x : Coh (U.product.system c.χ lam)) :
    x ∈ (U.data c lam).cutoff L ↔ U.product.familyAV c lam x ⊆ L := by
  rw [Coefficients.cutoff,mem_families,Products.familyAV,Set.iUnion_subset_iff]
  simp_rw [classAV_subset]
  rfl

theorem finite (h : FiniteReal X) :
    FiniteDimensional ℂ (Coh (U.product.system c.χ lam)) := by
  obtain ⟨q,hr,_⟩ := Q.regular lam R.root_geometry
  let W := (U.product.system c.χ lam).block q
  let s := {i | Generalized (c.χ (lam+q.val)) (X.obj i).M}
  have : Finite s := (h.2.2 _).to_subtype
  have : FiniteDimensional ℂ W := Module.Finite.of_basis (basalBasis (irrBasis J) s W rfl)
  exact FiniteDimensional.of_injective (K := ℂ) (V := Coh (U.product.system c.χ lam))
    (V₂ := W) ((U.product.system c.χ lam).evaluation q)
    (U.product.injective c lam R.root_geometry H.centre.2 T.invariantCharacters C.orbits
      (fun i ↦ (X.simple i).1) q hr)

variable (Z : Standards R Y) (P : Products T Y.obj)
  [V : BMSZ.LocalAssumptions.HighestCharacters Z]
  [E : BMSZ.LocalAssumptions.FunctorTest Z P U c]

/-- The isomorphism including the singular parameters, for any cutoff. -/
def prop_5_1 (Z : Standards R Y) (P : Products T Y.obj)
    [V : BMSZ.LocalAssumptions.HighestCharacters Z]
    [E : BMSZ.LocalAssumptions.FunctorTest Z P U c] :
    (U.data c lam).quotient L (Q.wallIn lam μ) ≃ₗ[ℂ]
      (U.data c lam).fibre L μ := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  let w := U.product.invariant c lam H.centre.2 T.invariantCharacters
  let live := fun i ↦ (X.simple i).1
  let p := (Q.regular lam R.root_geometry).choose
  have hr := (Q.regular lam R.root_geometry).choose_spec.1
  refine (U.data c lam).descend L
    (U.product.shifts c lam w R.root_geometry H.centre.2 C.orbits live)
    (Q.free lam R.root_geometry (q := p) hr) μ (Q.wallIn lam μ)
    (Q.stabilizes lam μ R.root_geometry)
    (U.product.diagonal c lam w R.root_geometry H.centre.2 C.orbits live) ?_
  intro y hy
  obtain ⟨x,hx⟩ := (U.theorem_4_1 c lam Z P μ).1 ⟨y,hy⟩
  exact ⟨x,congrArg Subtype.val hx⟩

theorem prop_5_1_mk (x : (U.data c lam).cutoff L) :
    (U.prop_5_1 c lam L μ Z P ((U.data c lam).project L (Q.wallIn lam μ) x)).val = x.val.val μ := rfl

include Z P V E in
theorem count (h : FiniteReal X) :
    Nat.card (irreducibles X c lam L μ) =
      (U.data c lam).trivialMultiplicity L (Q.wallIn lam μ) := by
  have := R.root_geometry.finite
  have := U.finite c lam h
  exact (finrank_eq_nat_card_basis (U.fibreBasis c lam L μ)).symm.trans
    ((U.prop_5_1 c lam L μ Z P).finrank_eq.symm.trans ((U.data c lam).rank L (Q.wallIn lam μ)))

end RealProducts
end BMSZ.Counting.Continuation.AV
