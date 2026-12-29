import CombUnipotent.Annihilator.Evaluation

/-!
# Restriction to the root-lattice coset

The tensor factors in the sublattice are taken from the original
presentation. A common regular value proves the isomorphism.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall RealTorus.Coherent Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q Q' : R.Lattice}
  {T : Tensors Q} {I J : Type} {M : I → Fibre D.U}

theorem Flag.Roots.weights_inclusion (h : Q'.Q ≤ Q.Q) (V : Fibre D.U) (s : Multiset Q'.Q) :
    Flag.Roots.WeightsOf (B := B) Q'.Q V s →
    Flag.Roots.WeightsOf (B := B) Q.Q V (s.map (AddSubgroup.inclusion h)) := by
  rintro ⟨n,b,w,rfl,hb⟩
  exact ⟨n,b,AddSubgroup.inclusion h ∘ w,Multiset.map_map ..,hb⟩

namespace Tensors
variable (T : Tensors Q) (h : Q'.Q ≤ Q.Q)

/-- Use only finite tensor representatives with weights in the
smaller lattice and keep their actual actions unchanged. -/
structure Small where
  f : T.F
  s : Multiset Q'.Q
  agrees : T.weights f = s.map (AddSubgroup.inclusion h)
  valid : Flag.Roots.WeightsOf (B := B) Q'.Q (T.obj f) s

theorem valid_of_equivalent {X Y : Fibre D.U} (e : Equivalent X Y)
    {s : Multiset Q.Q} (hx : Flag.Roots.WeightsOf (B := B) Q.Q X s) :
    Flag.Roots.WeightsOf (B := B) Q.Q Y s := by
  obtain ⟨e,he⟩ := e
  obtain ⟨n,b,w,rfl,h⟩ := hx
  refine ⟨n,b.map e,w,rfl,fun H i ↦ ?_⟩
  rw [Basis.map_apply,← he,← map_smul,← map_sub]
  have ht := Submodule.mem_map_of_mem (f := e.toLinearMap) (h H i)
  rw [Submodule.map_span,Set.image_image] at ht
  exact ht

def restrict : Tensors Q' where
  F := T.Small h
  obj t := T.obj t.f
  weights t := t.s
  valid t := t.valid
  complete V s hv := by
    obtain ⟨f,he,hs⟩ := T.complete V _ (Flag.Roots.weights_inclusion h V s hv)
    exact ⟨⟨f,s,hs,valid_of_equivalent he hv⟩,he,rfl⟩

end Tensors

namespace Products
variable (P : Products T M) (c : Central R) (lam : B.Weight) (h : Q'.Q ≤ Q.Q)

def restrict (h : Q'.Q ≤ Q.Q) : Products (T.restrict h) M where
  obj t := P.obj t.f
  n t := P.n t.f
  basis t := P.basis t.f
  action t := P.action t.f
  degree t := P.degree t.f
  identify t := P.identify t.f
  factors t := P.factors t.f
  series t := P.series t.f

def inclusion :
    (P.system c.χ lam).Inclusion ((P.restrict h).system c.χ lam) 0 (AddSubgroup.inclusion h) where
  block q := by rw [zero_add]; rfl
  lift t := t.f
  tensor _ := rfl
  weights t := t.agrees

/-- Surjectivity is needed only at one common point, on the larger side. -/
theorem restriction_bijective (hg : RootGeometry R) (ho : CentreOrbits R)
    (ht : InvariantCharacters T) (ha : OrbitCharacters T)
    (ht' : InvariantCharacters (T.restrict h)) (ha' : OrbitCharacters (T.restrict h))
    (live : ∀ i, Nontrivial (M i).V)
    (sur : ∀ q, Function.Surjective ((P.system c.χ lam).evaluation q)) :
    Function.Bijective (RealTorus.Coherent.map (P.inclusion c lam h).compatible) := by
  obtain ⟨q,hr,_⟩ := Q'.regular lam hg
  let p := 0 + AddSubgroup.inclusion h q
  have he : lam+p.val = lam+q.val := by simp [p]
  have hp := P.injective c lam hg ho ht ha live p (he.symm ▸ hr)
  have hq := (P.restrict h).injective c lam hg ho ht' ha' live q hr
  apply bijective_of_regular _ q (fun _ _ e ↦ hp (Subtype.ext e))
    (fun _ _ e ↦ hq (Subtype.ext e))
  intro Ψ
  have hv : Ψ.val q ∈ (P.system c.χ lam).block p := (P.inclusion c lam h).block q ▸ Ψ.prop.1 q
  obtain ⟨x,hx⟩ := sur p ⟨_,hv⟩
  exact ⟨x,congrArg Subtype.val hx⟩

end Products

namespace RealProducts
variable {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {X : RealLabels S J} (U : RealProducts T X)
  (c : Central R) (lam : B.Weight) (h : Q'.Q ≤ Q.Q)
  (Z : Standards R Y) (P : Products T Y.obj)
  [H : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [C' : BMSZ.LocalAssumptions.FiniteCharacters (T.restrict h)]
  [V : BMSZ.LocalAssumptions.HighestCharacters Z]
  [E : BMSZ.LocalAssumptions.FunctorTest Z P U c]

include Z P H C C' V E in
theorem lemma_4_4 : Function.Bijective
    (RealTorus.Coherent.map (U.product.inclusion c lam h).compatible) :=
  U.product.restriction_bijective c lam h R.root_geometry H.centre.2
    T.invariantCharacters C.orbits (T.restrict h).invariantCharacters C'.orbits (fun i ↦ (X.simple i).1)
    (fun q ↦ (U.theorem_4_1 c lam Z P q).1)

end RealProducts

end BMSZ.Counting.Continuation.AV
