import CombUnipotent.Specht.CartanDiscrepancyD
import CombUnipotent.CountingProof.WeylEvenInduction

/-! # The printed and corrected type D summands as induced modules

In Counting 8.2 the prime on the c-block cuts out the kernel of one
quadratic character. The explicit isomorphisms below are equivariant
before the final restriction. We use the coinvariant model of induction.
-/

noncomputable section

namespace BMSZ.Counting.Wreath.TypeD
open Representation SignedPerm Induction

section Stages

variable {H K G : Type} [Group H] [Group K] [Group G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {i : H →* K} (j : K →* G) {σ : Representation ℂ H V} {ρ : Representation ℂ K W}
  (e : (ind i σ).Equiv ρ)

private def flatten (i : H →* K) (σ : Representation ℂ H V) (g : G) :
    IndV i σ →ₗ[ℂ] IndV (j.comp i) σ :=
  descend i σ (fun k ↦ IndV.mk (j.comp i) σ (j k * g)) (by
    intro h k v
    rw [map_mul, mul_assoc]
    exact relation (j.comp i) σ h (j k * g) v)

private theorem flatten_mk (g : G) (k : K) (v : V) :
    flatten j i σ g (IndV.mk i σ k v) = IndV.mk (j.comp i) σ (j k * g) v :=
  descend_mk _ _ _ _ _ _

private theorem flatten_rel (k : K) (g : G) (u : IndV i σ) :
    flatten j i σ (j k * g) (ind i σ k u) = flatten j i σ g u := by
  suffices flatten j i σ (j k * g) ∘ₗ ind i σ k = flatten j i σ g from
    LinearMap.congr_fun this u
  apply Induction.ext i σ
  intro l v
  rw [LinearMap.comp_apply, ind_mk, flatten_mk, flatten_mk, map_mul, map_inv,
    mul_assoc, inv_mul_cancel_left]

private def unstage : IndV j ρ →ₗ[ℂ] IndV (j.comp i) σ :=
  descend j ρ (fun g ↦ flatten j i σ g ∘ₗ e.symm.toLinearMap) (by
    intro k g w
    have he : e.symm (ρ k w) = ind i σ k (e.symm w) :=
      LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' k) w
    change flatten j i σ (j k * g) (e.symm (ρ k w)) = flatten j i σ g (e.symm w)
    rw [he, flatten_rel])

private theorem unstage_mk (g : G) (w : W) :
    unstage j e (IndV.mk j ρ g w) = flatten j i σ g (e.symm w) := by
  rw [unstage, descend_mk]
  rfl

private def stage : IndV (j.comp i) σ →ₗ[ℂ] IndV j ρ :=
  descend (j.comp i) σ
    (fun g ↦ IndV.mk j ρ g ∘ₗ e.toLinearMap ∘ₗ IndV.mk i σ 1) (by
    intro h g v
    have hv : IndV.mk i σ 1 (σ h v) = ind i σ (i h) (IndV.mk i σ 1 v) := by
      rw [ind_mk, one_mul]
      simpa only [mul_inv_cancel] using relation i σ h (i h)⁻¹ v
    have he : e (ind i σ (i h) (IndV.mk i σ 1 v)) = ρ (i h) (e (IndV.mk i σ 1 v)) :=
      LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (i h)) _
    change IndV.mk j ρ (j (i h) * g) (e (IndV.mk i σ 1 (σ h v))) =
      IndV.mk j ρ g (e (IndV.mk i σ 1 v))
    rw [hv, he, relation])

private theorem stage_mk (g : G) (v : V) :
    stage j e (IndV.mk (j.comp i) σ g v) = IndV.mk j ρ g (e (IndV.mk i σ 1 v)) := by
  rw [stage, descend_mk]
  rfl

private theorem stage_flatten (g : G) (u : IndV i σ) :
    stage j e (flatten j i σ g u) = IndV.mk j ρ g (e u) := by
  suffices stage j e ∘ₗ flatten j i σ g = IndV.mk j ρ g ∘ₗ e.toLinearMap from
    LinearMap.congr_fun this u
  apply Induction.ext i σ
  intro k v
  have he : e (ind i σ k (IndV.mk i σ k v)) = ρ k (e (IndV.mk i σ k v)) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' k) _
  rw [ind_mk, mul_inv_cancel] at he
  rw [LinearMap.comp_apply, flatten_mk, stage_mk, he, relation]
  rfl

/-- Induction in stages with the specified isomorphism on the inner induction. -/
def stageEquiv : (ind (j.comp i) σ).Equiv (ind j ρ) := by
  have hl : unstage j e ∘ₗ stage j e = LinearMap.id := by
    apply Induction.ext (j.comp i) σ
    intro g v
    rw [LinearMap.comp_apply, stage_mk, unstage_mk,
      show ∀ u, e.symm (e u) = u from e.left_inv, flatten_mk, map_one, one_mul]
    rfl
  have hr : stage j e ∘ₗ unstage j e = LinearMap.id := by
    apply Induction.ext j ρ
    intro g w
    rw [LinearMap.comp_apply, unstage_mk, stage_flatten,
      show ∀ w, e (e.symm w) = w from e.right_inv]
    rfl
  let u : IndV (j.comp i) σ ≃ₗ[ℂ] IndV j ρ :=
    { stage j e with
      invFun := unstage j e
      left_inv := fun x ↦ LinearMap.congr_fun hl x
      right_inv := fun y ↦ LinearMap.congr_fun hr y }
  refine Representation.Equiv.mk u (fun x ↦ ?_)
  apply Induction.ext (j.comp i) σ
  intro g v
  change stage j e (ind (j.comp i) σ x (IndV.mk _ _ g v)) =
    ind j ρ x (stage j e (IndV.mk _ _ g v))
  rw [ind_mk, stage_mk, stage_mk, ind_mk]

theorem stageEquiv_mk (g : G) (v : V) :
    stageEquiv j e (IndV.mk (j.comp i) σ g v) =
      IndV.mk j ρ g (e (IndV.mk i σ 1 v)) :=
  stage_mk j e g v

end Stages

section Sum

variable {K G V W : Type} [Group K] [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (j : K →* G)
  (α : Representation ℂ K V) (β : Representation ℂ K W)

private def apart : IndV j (α.prod β) →ₗ[ℂ] IndV j α × IndV j β :=
  descend j (α.prod β) (fun g ↦ (IndV.mk j α g).prodMap (IndV.mk j β g)) (by
    rintro k g ⟨v,w⟩
    exact Prod.ext (relation j α k g v) (relation j β k g w))

private theorem apart_mk (g : G) (v : V) (w : W) :
    apart j α β (IndV.mk j (α.prod β) g (v,w)) = (IndV.mk j α g v, IndV.mk j β g w) := by
  rw [apart, descend_mk]
  rfl

/-- Splitting the induced direct sum into the two induced summands. -/
def sumEquiv : (ind j (α.prod β)).Equiv ((ind j α).prod (ind j β)) := by
  let l : IndV j α →ₗ[ℂ] IndV j (α.prod β) :=
    descend j α (fun g ↦ IndV.mk j (α.prod β) g ∘ₗ LinearMap.inl ℂ V W) (by
      intro k g v
      have h := relation j (α.prod β) k g (v,0)
      change IndV.mk j (α.prod β) (j k * g) (α k v, β k 0) = _ at h
      rw [map_zero] at h
      exact h)
  let r : IndV j β →ₗ[ℂ] IndV j (α.prod β) :=
    descend j β (fun g ↦ IndV.mk j (α.prod β) g ∘ₗ LinearMap.inr ℂ V W) (by
      intro k g w
      have h := relation j (α.prod β) k g (0,w)
      change IndV.mk j (α.prod β) (j k * g) (α k 0, β k w) = _ at h
      rw [map_zero] at h
      exact h)
  have fl (g : G) (v : V) : l (IndV.mk j α g v) = IndV.mk j (α.prod β) g (v,0) := by
    unfold l
    rw [descend_mk]
    rfl
  have fr (g : G) (w : W) : r (IndV.mk j β g w) = IndV.mk j (α.prod β) g (0,w) := by
    unfold r
    rw [descend_mk]
    rfl
  have hl : apart j α β ∘ₗ l = LinearMap.inl ℂ (IndV j α) (IndV j β) := by
    apply Induction.ext j α
    intro g v
    rw [LinearMap.comp_apply, fl, apart_mk, map_zero]
    rfl
  have hr : apart j α β ∘ₗ r = LinearMap.inr ℂ (IndV j α) (IndV j β) := by
    apply Induction.ext j β
    intro g w
    rw [LinearMap.comp_apply, fr, apart_mk, map_zero]
    rfl
  have h : l.coprod r ∘ₗ apart j α β = LinearMap.id := by
    apply Induction.ext j (α.prod β)
    rintro g ⟨v,w⟩
    rw [LinearMap.comp_apply, apart_mk, LinearMap.coprod_apply, fl, fr, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add]
    rfl
  let u : IndV j (α.prod β) ≃ₗ[ℂ] IndV j α × IndV j β :=
    { apart j α β with
      invFun := l.coprod r
      left_inv := fun x ↦ LinearMap.congr_fun h x
      right_inv := by
        rintro ⟨a,b⟩
        change apart j α β (l a + r b) = (a,b)
        rw [map_add, ← LinearMap.comp_apply, hl, ← LinearMap.comp_apply (apart j α β) r, hr]
        exact Prod.ext (add_zero a) (zero_add b) }
  refine Representation.Equiv.mk u (fun x ↦ ?_)
  apply Induction.ext j (α.prod β)
  rintro g ⟨v,w⟩
  change apart j α β (ind j _ x (IndV.mk _ _ g (v,w))) =
    ((ind j α).prod (ind j β)) x (apart j α β (IndV.mk _ _ g (v,w)))
  rw [ind_mk, apart_mk, apart_mk]
  exact Prod.ext (ind_mk j α x g v).symm (ind_mk j β x g w).symm

theorem sumEquiv_mk (g : G) (v : V) (w : W) :
    sumEquiv j α β (IndV.mk j (α.prod β) g (v,w)) =
      (IndV.mk j α g v, IndV.mk j β g w) :=
  apart_mk j α β g v w

end Sum

section Quadratic

variable {H K G : Type} [Group H] [Group K] [Group G] {i : H →* K} {ε : K →* ℂ}
  {a : K} (j : K →* G) (χ : K →* ℂ) (h : Double i ε a)

private def linePair (ε : K →* ℂ) :
    ((characterLine χ).prod (twist ε (characterLine χ))).Equiv
      ((characterLine χ).prod (characterLine (χ * ε))) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) (by
    intro k
    apply LinearMap.ext
    rintro ⟨x,y⟩
    refine Prod.ext rfl ?_
    change ε k * (χ k * y) = χ k * ε k * y
    rw [← mul_assoc, mul_comm (ε k)])

private def splitLine (h : Double i ε a) :
    (ind (j.comp i) ((characterLine χ).comp i)).Equiv
      ((ind j (characterLine χ)).prod (ind j (characterLine (χ * ε)))) :=
  (stageEquiv j ((Induction.double (characterLine χ) h).trans (linePair χ ε))).trans
    (sumEquiv j (characterLine χ) (characterLine (χ * ε)))

private theorem splitLine_mk (g : G) (z : ℂ) :
    splitLine j χ h (IndV.mk (j.comp i) ((characterLine χ).comp i) g z) =
      (IndV.mk j (characterLine χ) g z, IndV.mk j (characterLine (χ * ε)) g z) := by
  have h1 : ((Induction.double (characterLine χ) h).trans (linePair χ ε))
      (IndV.mk i ((characterLine χ).comp i) 1 z) = (z,z) := by
    change Induction.double (characterLine χ) h _ = (z,z)
    rw [Induction.double_mk]
    simp only [inv_one, map_one, one_apply_eq_self, one_smul]
  rw [splitLine, Representation.Equiv.trans_apply, stageEquiv_mk, h1, sumEquiv_mk]

end Quadratic

variable (t s r c d : ℕ)

/-- Inclusion of the printed product into the product with the full c-block. -/
def printedInclusion : Factors true t s r c d →* Factors false t s r c d :=
  (cKernel t s r c d).subtype.comp (printedEquiv t s r c d).toMonoidHom

section Reindex

variable {H G V W : Type} [Group H] [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {i j : H →* G}
  {σ τ : Representation ℂ H V} {ρ : Representation ℂ G W}

private def reindex (hi : i = j) (hs : σ = τ) (e : (ind j τ).Equiv ρ) :
    (ind i σ).Equiv ρ := by
  subst j τ
  exact e

private theorem reindex_mk (hi : i = j) (hs : σ = τ) (e : (ind j τ).Equiv ρ)
    (g : G) (v : V) :
    reindex hi hs e (IndV.mk i σ g v) = e (IndV.mk j τ g v) := by
  subst j τ
  rfl

end Reindex

private theorem printed_embed :
    embed true t s r c d = (embed false t s r c d).comp (printedInclusion t s r c d) := by
  exact MonoidHom.ext fun _ ↦ rfl

private theorem printed_line :
    characterLine (inducing true t s r c d) =
      (characterLine (inducing false t s r c d)).comp (printedInclusion t s r c d) := by
  exact MonoidHom.ext fun _ ↦ rfl

private theorem empty_surjective :
    Function.Surjective (printedInclusion t s r 0 d) := by
  intro k
  have hk : k ∈ cKernel t s r 0 d := by
    rw [cKernel, even_empty, Subgroup.comap_top]
    exact Subgroup.mem_top _
  exact ⟨(printedEquiv t s r 0 d).symm ⟨k,hk⟩,rfl⟩

/-- With no c coordinates the two signed-group inductions are isomorphic. -/
def printedEmpty :
    (ind (embed true t s r 0 d) (characterLine (inducing true t s r 0 d))).Equiv
      (ind (embed false t s r 0 d) (characterLine (inducing false t s r 0 d))) :=
  reindex (printed_embed t s r 0 d) (printed_line t s r 0 d) <|
    stageEquiv (embed false t s r 0 d)
      (full (printedInclusion t s r 0 d) (characterLine (inducing false t s r 0 d))
        (empty_surjective t s r d))

theorem printedEmpty_mk (g : SignedPerm (Coordinates t s r 0 d)) (z : ℂ) :
    printedEmpty t s r d
      (IndV.mk (embed true t s r 0 d) (characterLine (inducing true t s r 0 d)) g z) =
    IndV.mk (embed false t s r 0 d) (characterLine (inducing false t s r 0 d)) g z := by
  rw [printedEmpty, reindex_mk, stageEquiv_mk, full_mk]
  simp only [inv_one, map_one, one_apply_eq_self]

private theorem printed_double (hc : 0 < c) :
    Double (printedInclusion t s r c d) (parity.comp (cProjection t s r c d))
      (c_cut t s r c d hc.ne').odd.choose := by
  let h := c_cut t s r c d hc.ne'
  refine ⟨Subtype.val_injective.comp (printedEquiv t s r c d).injective,
    h.sq, fun k ↦ ?_, h.odd.choose_spec⟩
  rw [← h.mem]
  constructor
  · rintro ⟨x,rfl⟩
    exact (printedEquiv t s r c d x).prop
  · intro hk
    exact ⟨(printedEquiv t s r c d).symm ⟨k,hk⟩,rfl⟩

/-- The full signed-group isomorphism before restricting the printed term to type D. -/
def printedSplit (hc : 0 < c) :
    (ind (embed true t s r c d) (characterLine (inducing true t s r c d))).Equiv
      ((ind (embed false t s r c d) (characterLine (inducing false t s r c d))).prod
        (ind (embed false t s r c d)
          (characterLine (inducing false t s r c d * parity.comp (cProjection t s r c d))))) :=
  reindex (printed_embed t s r c d) (printed_line t s r c d) <|
    splitLine (embed false t s r c d) (inducing false t s r c d)
      (printed_double t s r c d hc)

theorem printedSplit_mk (hc : 0 < c) (g : SignedPerm (Coordinates t s r c d)) (z : ℂ) :
    printedSplit t s r c d hc
      (IndV.mk (embed true t s r c d) (characterLine (inducing true t s r c d)) g z) =
    (IndV.mk (embed false t s r c d) (characterLine (inducing false t s r c d)) g z,
     IndV.mk (embed false t s r c d)
       (characterLine (inducing false t s r c d * parity.comp (cProjection t s r c d))) g z) := by
  rw [printedSplit, reindex_mk, splitLine_mk]

/-- The inverse works with any element odd on the c-block. -/
theorem printedSplit_inverse_mk (hc : 0 < c)
    (a : Factors false t s r c d) (ha : parity (cProjection t s r c d a) = -1)
    (g : SignedPerm (Coordinates t s r c d)) (x y : ℂ) :
    let j := embed false t s r c d
    let χ := inducing false t s r c d
    let ε := parity.comp (cProjection t s r c d)
    let p := IndV.mk (embed true t s r c d) (characterLine (inducing true t s r c d))
    (printedSplit t s r c d hc).symm
      (IndV.mk j (characterLine χ) g x, IndV.mk j (characterLine (χ * ε)) g y) =
      p g ((x+y)/2) + p (j a * g) (χ a * ((x-y)/2)) := by
  intro j χ ε p
  let e := printedSplit t s r c d hc
  let u := IndV.mk j (characterLine χ)
  let v := IndV.mk j (characterLine (χ * ε))
  have hf (b z) : e (p b z) = (u b z, v b z) := printedSplit_mk t s r c d hc b z
  have hu (z) : u (j a * g) (χ a * z) = u g z := relation j (characterLine χ) a g z
  have hv (z) : v (j a * g) (χ a * z) = v g (-z) := by
    have h := relation j (characterLine (χ * ε)) a g (-z)
    change v (j a * g) (χ a * ε a * -z) = _ at h
    rw [show ε a = -1 from ha, mul_neg_one, neg_mul_neg] at h
    exact h
  apply e.toLinearEquiv.injective
  change e (e.symm (u g x, v g y)) = e (p g _ + p (j a * g) _)
  rw [show e (e.symm (u g x, v g y)) = _ from e.right_inv _, map_add, hf, hf, hu, hv,
    Prod.mk_add_mk, ← map_add, ← map_add]
  rw [show (x+y)/2 + (x-y)/2 = x by ring, show (x+y)/2 + -((x-y)/2) = y by ring]

/-- The restricted induction statement with the homomorphisms and characters written out. -/
def cartanModuleSpec : Prop :=
  ∀ (t s r c d : ℕ),
    let ι := (even (Coordinates t s r c d)).subtype
    let A := (ind (embed true t s r c d) (characterLine (inducing true t s r c d))).comp ι
    let B := (ind (embed false t s r c d) (characterLine (inducing false t s r c d))).comp ι
    let C := (ind (embed false t s r c d)
      (characterLine (inducing false t s r c d * parity.comp (cProjection t s r c d)))).comp ι
    (c = 0 → Nonempty (Representation.Equiv A B)) ∧
      (0 < c → Nonempty (Representation.Equiv A (Representation.prod B C)))

/-- Restrict the isomorphism of the full signed modules to the even group. -/
theorem cartan_module_comparison :
    let ι := (even (Coordinates t s r c d)).subtype
    let χ := inducing false t s r c d
    let ε := parity.comp (cProjection t s r c d)
    let j := embed false t s r c d
    let A := (ind (embed true t s r c d) (characterLine (inducing true t s r c d))).comp ι
    let B := (ind j (characterLine χ)).comp ι
    let C := (ind j (characterLine (χ * ε))).comp ι
    (c = 0 → Nonempty (Representation.Equiv A B)) ∧
      (0 < c → Nonempty (Representation.Equiv A (Representation.prod B C))) := by
  dsimp only
  constructor
  · intro hc
    subst c
    let e := printedEmpty t s r d
    exact ⟨Representation.Equiv.mk e.toLinearEquiv
      (fun x ↦ e.toIntertwiningMap.isIntertwining' x.val)⟩
  · intro hc
    let e := printedSplit t s r c d hc
    exact ⟨Representation.Equiv.mk e.toLinearEquiv
      (fun x ↦ e.toIntertwiningMap.isIntertwining' x.val)⟩

end BMSZ.Counting.Wreath.TypeD
