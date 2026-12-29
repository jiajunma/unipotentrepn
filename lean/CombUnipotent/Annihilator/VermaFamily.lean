import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.Invariant
import CombUnipotent.Annihilator.Regular
import CombUnipotent.Annihilator.RegularLeft
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.Lift

/-! # The Verma basis of the space of coherent families -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q Q' : R.Lattice}
  {T : Tensors Q} {T' : Tensors Q'} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

/-- The indexed simple classes in a regular central block. -/
def orbit (hg : RootGeometry R) (hc : Z.Classification c)
    (ν : B.Weight) (hr : R.RegularWeight ν) : R.weyl ↪ I where
  toFun w := Z.label (w.val ν)
  inj' := hc.1.1.comp (hg.free _ hr)

theorem block (h : CentreOrbits R) (hg : RootGeometry R) (hc : Z.Classification c)
    (ν : B.Weight) (hr : R.RegularWeight ν) :
    Products.block Y.obj (c.χ ν) =
      basal (irrBasis I) (Set.range (Z.orbit c hg hc ν hr)) := by
  unfold Products.block
  congr 1
  ext i
  change Generalized (c.χ ν) (Y.obj i) ↔ _
  constructor
  · intro hz
    obtain ⟨μ,rfl⟩ := hc.1.2 i
    obtain ⟨w,rfl⟩ := (h c ν μ).mp (hz.unique (hc.2 μ) (Y.simple _).1)
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    rw [(h c ν (w.val ν)).mpr ⟨w,rfl⟩]
    exact hc.2 _

theorem coherent (ho : CentreOrbits R) (ht : InvariantCharacters T)
    (hf : Z.TensorIdentity P) (w : R.weyl) :
    IsCoherent (P.system c.χ lam) (fun q ↦ Z.verma (w.val (lam + q.val))) := by
  constructor
  · intro q
    change Z.verma _ ∈ Products.block Y.obj (c.χ (lam+q.val))
    rw [(ho c _ _).mpr ⟨w,rfl⟩]
    exact Z.in_block c _
  intro f q
  change T.F at f
  change P.tensor f (Z.verma (w.val (lam + q.val))) =
    ((T.weights f).map fun β ↦ Z.verma (w.val (lam + (q+β).val))).sum
  rw [hf]
  conv_lhs => rw [← ht w f,Multiset.map_map]
  simp only [Function.comp_def,AddSubgroup.coe_add,← add_assoc,map_add]
  rfl

variable (ho : CentreOrbits R) (ht : InvariantCharacters T) (hf : Z.TensorIdentity P)

def family (ho : CentreOrbits R) (ht : InvariantCharacters T) (hf : Z.TensorIdentity P)
    (w : R.weyl) : Coh (P.system c.χ lam) :=
  ⟨_,Z.coherent P c lam ho ht hf w⟩

theorem value (u : R.weyl) (q : Q.Q) :
    (Z.family P c lam ho ht hf u).val q = Z.verma (u.val (lam+q.val)) := rfl


variable (hg : RootGeometry R) (hc : Z.Classification c) (tr : Z.Triangular)
  (ha : OrbitCharacters T)

include ho ht hf hg hc tr in
theorem span_at (q : Q.Q) (hr : R.RegularWeight (lam+q.val)) :
    (P.system c.χ lam).block q ≤
      (Submodule.span ℂ (Set.range (Z.family P c lam ho ht hf))).map
        ((chart (P.invariant c lam ho ht)).value q) := by
  have := hg.finite
  obtain ⟨r,h⟩ := tr _ hr
  change Products.block Y.obj _ ≤ _
  rw [Z.block c ho hg hc _ hr]
  apply triangular_span _ _ r (fun w ↦ Z.factors (w.val (lam+q.val))) _ h
  exact fun k ↦ ⟨_,Submodule.subset_span (Set.mem_range_self k),rfl⟩

include ho ht hf hg hc tr ha in
theorem regular_evaluation (q : Q.Q) (hr : R.RegularWeight (lam+q.val)) :
    Function.Bijective ((P.system c.χ lam).evaluation q) := by
  refine ⟨P.injective c lam hg ho ht ha (fun i ↦ (Y.simple i).1) q hr,fun v ↦ ?_⟩
  obtain ⟨x,_,hx⟩ := Z.span_at P c lam ho ht hf hg hc tr q hr v.prop
  exact ⟨x,Subtype.ext hx⟩


include ho ht hf hg hc tr ha in
theorem eq_3_4 : Nonempty (StandardBasis (R := R) (Q := Q) (P.system c.χ lam) lam Z.verma) := by
  have := hg.finite
  obtain ⟨q,hr,_⟩ := Q.regular lam hg
  let ev : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I := (chart (P.invariant c lam ho ht)).value q
  let S := Submodule.span ℂ (Set.range (Z.family P c lam ho ht hf))
  have hi : Function.Injective ev := Chart.injective _
    (P.injective c lam hg ho ht ha (fun i ↦ (Y.simple i).1) q hr)
  have hp : ∀ x, x ∈ S := by
    intro x
    obtain ⟨y,hy,he⟩ := Z.span_at P c lam ho ht hf hg hc tr q hr (x.property.1 q)
    exact hi he ▸ hy
  have hrange : LinearMap.range ev = basal (irrBasis I)
      (Set.range (Z.orbit c hg hc (lam+q.val) hr)) := by
    rw [← Z.block c ho hg hc _ hr]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property.1 q
    intro z hz
    obtain ⟨y,_,he⟩ := Z.span_at P c lam ho ht hf hg hc tr q hr hz
    exact ⟨y,he⟩
  let b : Basis R.weyl ℂ (Coh (P.system c.χ lam)) :=
    basisIn (V := Coh (P.system c.χ lam)) (U := KGroup I) (irrBasis I)
      (Z.orbit c hg hc _ hr) (f := ev) (hinj := hi) (he := hrange)
  obtain ⟨a,he⟩ := basis_of_span b (Z.family P c lam ho ht hf) hp
  exact ⟨⟨a,fun u p ↦ by rw [he]; rfl⟩⟩

variable [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]

/-- The actual Verma basis obtained by applying the separately stated inputs. -/
def basis : StandardBasis (R := R) (Q := Q) (P.system c.χ lam) lam Z.verma :=
  (Z.eq_3_4 P c lam A.centre.2 T.invariantCharacters (H.tensor P) R.root_geometry
    (H.classification c) H.triangular C.orbits).some

/-- Restriction between two actual highest weight systems. A common
point in the smaller coset is used as origin for both lattices. -/
def restriction (P' : Products T' Y.obj) [BMSZ.LocalAssumptions.FiniteCharacters T']
    (h : Q'.Q ≤ Q.Q) : Coh (P.system c.χ lam) ≃ₗ[ℂ] Coh (P'.system c.χ lam) :=
  (Z.basis P c lam).restriction (Z.basis P' c lam) h

variable (P' : Products T' Y.obj) [C' : BMSZ.LocalAssumptions.FiniteCharacters T']
  (h : Q'.Q ≤ Q.Q)

theorem lemma_3_4 (x : Coh (P.system c.χ lam)) :
    (∀ q, (Z.restriction P c lam P' h x).val q = x.val (AddSubgroup.inclusion h q)) ∧
    (∀ g, Z.restriction P c lam P' h ((Z.basis P c lam).action g x) =
      (Z.basis P' c lam).action g (Z.restriction P c lam P' h x)) ∧
    (∀ (g : Q.stabilizer lam) (g' : Q'.stabilizer lam), g.val = g'.val →
      Z.restriction P c lam P' h
        (RealTorus.Coherent.System.continuation (P.invariant c lam A.centre.2 T.invariantCharacters) g x) =
      RealTorus.Coherent.System.continuation (P'.invariant c lam A.centre.2 T'.invariantCharacters) g'
        (Z.restriction P c lam P' h x)) :=
  ⟨fun q ↦ StandardBasis.apply_restriction _ _ h x q,
    fun g ↦ StandardBasis.equivariant_left _ _ h g x,
    fun g g' e ↦ StandardBasis.equivariant_right _ _ h _ _ g g' e x⟩

end Standards
end BMSZ.Counting.Continuation.AV
