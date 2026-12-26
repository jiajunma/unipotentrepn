/-
Adapted from OpenAI, openai/math (Apache-2.0). See README.md and LICENSE here.
Changes include selective imports, extracted declarations and Lean 4.37 updates.
-/
import CombUnipotent.Specht.SpechtSubmodule

namespace OAI

noncomputable section

open scoped TensorProduct

namespace Saxl

/- The ordinary bilinear coordinate pairing restricted to any invariant word subspace. -/
def subrepPairMap {n d : ℕ} (S : Subrepresentation (wordRep n d)) :
    Representation.IntertwiningMap S.toRepresentation S.toRepresentation.dual where
  toLinearMap :=
    { toFun := fun x =>
        { toFun := fun y => dotProduct x.val y.val
          map_add' := by intro y z; exact dotProduct_add _ _ _
          map_smul' := by intro a y; exact dotProduct_smul a _ _ }
      map_add' := by intro x y; ext z; exact add_dotProduct _ _ _
      map_smul' := by intro a x; ext z; exact smul_dotProduct a _ _ }
  isIntertwining' g := by
    ext x y
    exact wordPair_move g x.val y.val

lemma subrepPairMap_injective {n d : ℕ} (S : Subrepresentation (wordRep n d))
    (hS : ∀ x ∈ S.toSubmodule, star x ∈ S.toSubmodule) :
    Function.Injective (subrepPairMap S) := by
  classical
  apply (subrepPairMap S).toLinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hh : subrepPairMap S x = 0 := hx
  have hz : dotProduct x.val (star x.val) = 0 :=
    congrArg (fun f : Module.Dual ℂ S.toSubmodule => f ⟨star x.val, hS x.val x.property⟩) hh
  let : PartialOrder ℂ := RCLike.toPartialOrder
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  exact Subtype.ext (dotProduct_self_star_eq_zero.mp hz)

/- Complex conjugation-stable invariant word subspaces are canonically self-dual
via bilinear evaluation, yielding equivariant projections. -/
def subrepSelfDual {n d : ℕ} (S : Subrepresentation (wordRep n d))
    (hS : ∀ x ∈ S.toSubmodule, star x ∈ S.toSubmodule) :
    Representation.Equiv S.toRepresentation S.toRepresentation.dual :=
  (subrepPairMap S).ofBijective
    ⟨subrepPairMap_injective S hS,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℂ) (V := S.toSubmodule)).symm).mp (subrepPairMap_injective S hS)⟩

/- Actual self-duality of every complex Specht representation. -/
def spechtSelfDual {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) :
    Representation.Equiv (spechtRep t) (spechtRep t).dual :=
  subrepSelfDual (spechtSub t) (fun _ hx => cyclic_star _ (polytabloid_real t) hx)

/- Restriction of the ambient bilinear coordinate pairing to an invariant subspace. -/
def subrepPairFromAmbient {n d : ℕ} (S : Subrepresentation (wordRep n d)) :
    Representation.IntertwiningMap (wordRep n d) S.toRepresentation.dual where
  toLinearMap :=
    { toFun := fun x =>
        { toFun := fun y => dotProduct x y.val
          map_add' := by intro y z; exact dotProduct_add _ _ _
          map_smul' := by intro a y; exact dotProduct_smul a _ _ }
      map_add' := by intro x y; ext z; exact add_dotProduct _ _ _
      map_smul' := by intro a x; ext z; exact smul_dotProduct a _ _ }
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact wordPair_move g x y.val

/- The genuine equivariant orthogonal-coordinate projection. -/
def subrepProject {n d : ℕ} (S : Subrepresentation (wordRep n d))
    (hS : ∀ x ∈ S.toSubmodule, star x ∈ S.toSubmodule) :
    Representation.IntertwiningMap (wordRep n d) S.toRepresentation :=
  (subrepSelfDual S hS).symm.toIntertwiningMap.comp (subrepPairFromAmbient S)

lemma subrepProject_pair {n d : ℕ} (S : Subrepresentation (wordRep n d))
    (hS : ∀ x ∈ S.toSubmodule, star x ∈ S.toSubmodule)
    (x : WordSpace n d) (y : S.toSubmodule) :
    dotProduct (subrepProject S hS x).val y.val = dotProduct x y.val := by
  have hh := (subrepSelfDual S hS).apply_symm_apply (subrepPairFromAmbient S x)
  exact congrArg (fun f : Module.Dual ℂ S.toSubmodule => f y) hh

end Saxl

end

end OAI

namespace OAI

noncomputable section

open scoped TensorProduct

namespace Saxl
/- A change of tableau enumeration only applies a position permutation. -/
def tableauMove {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) : Equiv.Perm (Fin n) :=
  s.trans t.symm

@[simp] lemma tableauMove_apply {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) (i : Fin n) :
    t (tableauMove s t i) = s i := by simp [tableauMove]

@[simp] lemma tableauMove_inv_apply {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) (i : Fin n) :
    s ((tableauMove s t)⁻¹ i) = t i := by simp [tableauMove, Equiv.Perm.inv_def]

def columnMove {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) :
    columnGroup s ≃ columnGroup t where
  toFun h := ⟨tableauMove s t * h.val * (tableauMove s t)⁻¹, by
    intro i
    simp only [Equiv.Perm.mul_apply, tableauMove_apply]
    rw [h.property, tableauMove_inv_apply]⟩
  invFun h := ⟨(tableauMove s t)⁻¹ * h.val * tableauMove s t, by
    intro i
    simp only [Equiv.Perm.mul_apply, tableauMove_inv_apply]
    rw [h.property, tableauMove_apply]⟩
  left_inv h := by apply Subtype.ext; simp [mul_assoc]
  right_inv h := by apply Subtype.ext; simp [mul_assoc]

lemma rowWord_move {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) :
    rowWord t = rowWord s ∘ ((tableauMove s t)⁻¹ : Equiv.Perm (Fin n)) := by
  funext i
  apply Fin.ext
  exact congrArg (fun c : μ.cells => c.val.1) (tableauMove_inv_apply s t i).symm

lemma polytabloid_move {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) :
    polytabloid t = wordRep n (μ.colLen 0) (tableauMove s t) (polytabloid s) := by
  classical
  let := Fintype.ofFinite (columnGroup s)
  let := Fintype.ofFinite (columnGroup t)
  unfold polytabloid
  rw [map_sum]
  refine (Fintype.sum_equiv (columnMove s t).symm _ _ ?_)
  intro h
  let g := tableauMove s t
  change signC (h : Equiv.Perm (Fin n)) • wordRep n (μ.colLen 0) h.val (Pi.single (rowWord t) 1) =
    wordRep n (μ.colLen 0) g
      (signC ((columnMove s t).symm h).val •
        wordRep n (μ.colLen 0) ((columnMove s t).symm h).val (Pi.single (rowWord s) 1))
  have hs : signC ((columnMove s t).symm h).val = signC h.val := by
    change signC (g⁻¹ * h.val * g) = signC h.val
    rw [map_mul, map_mul, signC_inv]
    calc signC g * signC h.val * signC g = signC h.val * (signC g * signC g) := by ring
         _ = signC h.val := by rw [signC_mul_self, mul_one]
  rw [map_smul, hs]
  congr 1
  rw [← mul_apply_eq_comp, ← map_mul]
  change wordRep n (μ.colLen 0) h.val (Pi.single (rowWord t) 1) =
    wordRep n (μ.colLen 0) (g * (g⁻¹ * h.val * g)) (Pi.single (rowWord s) 1)
  have he : g * (g⁻¹ * h.val * g) = h.val * g := by group
  have hv : wordRep n (μ.colLen 0) g (Pi.single (rowWord s) 1) = Pi.single (rowWord t) 1 := by
    rw [wordRep_single, rowWord_move s t]
  rw [he, map_mul, mul_apply_eq_comp, hv]

lemma polytabloid_mem_all {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) :
    polytabloid t ∈ spechtSub s := by
  rw [polytabloid_move s t]
  exact (spechtSub s).apply_mem_toSubmodule _ (mem_cyclic _ _)

lemma spechtSub_tableau_independent {n : ℕ} {μ : YoungDiagram} (s t : Tableau n μ) :
    spechtSub s = spechtSub t := by
  apply le_antisymm
  · exact (cyclic_le _ _ _).mpr (polytabloid_mem_all t s)
  · exact (cyclic_le _ _ _).mpr (polytabloid_mem_all s t)

end Saxl

end

end OAI
