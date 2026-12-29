import CombUnipotent.Annihilator.Embedding
import CombUnipotent.Continuation.Counting

/-!
# A weighted upper bound from just one singular block

For the use in JAMS §2.4 and Proposition 3.6 there is a shorter argument.
One surviving highest weight with annihilator contained in the target ideal
suffices. On the real side any lifts of the independent classes will do.
The argument does not use a classification of real cells, the dual cell,
the support of all primitive ideals, or injectivity on Cartans.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module Representation JInduction
open scoped Classical

variable {G H B I K J N V W Z : Type} [Group G] [Fintype G]
  [Group H] [Group B] [Fintype B] [Fintype N]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
  {ρ : Representation ℂ G V} {σ : Representation ℂ H W} {τ : Representation ℂ G W}
  {D : Verma σ τ} {c : Basis K ℂ W} {b : Basis J ℂ V} {φ : B →* G}

/-- Averaging is used only to remove the columns killed on the wall. -/
def mean (ρ : Representation ℂ G V) (φ : B →* G) : V →ₗ[ℂ] V :=
  (Fintype.card B : ℂ)⁻¹ • ∑ g, ρ (φ g)

omit [Fintype G] in
theorem mean_apply (v : V) :
    mean ρ φ v = (Fintype.card B : ℂ)⁻¹ • ∑ g, ρ (φ g) v := by
  simp only [mean,LinearMap.smul_apply,LinearMap.sum_apply]

omit [Fintype G] in
theorem mean_fixed (e : V →ₗ[ℂ] Z) (he : ∀ g, e ∘ₗ ρ (φ g) = e) (v : V) :
    e (mean ρ φ v) = e v := by
  have ht (g : B) : e (ρ (φ g) v) = e v := LinearMap.congr_fun (he g) _
  rw [mean_apply,map_smul,map_sum]
  simp only [ht,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _

omit [Fintype G] in
theorem mean_killed {v : V} (s : B) (h : ρ (φ s) v = -v) : mean ρ φ v = 0 := by
  have e : mean ρ φ (ρ (φ s) v) = mean ρ φ v := by
    rw [mean_apply,mean_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun g ↦ ?_
    simp only [Equiv.coe_mulRight,map_mul]
    rfl
  rw [h,map_neg] at e
  have h₂ : (2 : ℂ) • mean ρ φ v = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact e
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

omit [Fintype G] in
theorem mean_commutes (f : ρ.IntertwiningMap τ) (v : V) :
    f (mean ρ φ v) = mean τ φ (f v) := by
  simp only [mean_apply,map_smul,map_sum,IntertwiningMap.isIntertwining]

/-- Right constituents in the specified two-sided span. -/
def highFactors (S : Resolution G N) (σ : Representation ℂ H W)
    (τ : Representation ℂ G W) (c : Basis K ℂ W) (k : K) : Set N :=
  {n | S.mult (highest σ τ c k) n ≠ 0}

/-- The right hand side of (5.1) with a chosen support condition. -/
def weightedSum (ρ : Representation ℂ G V) (φ : B →* G)
    (S : Resolution G N) (A : N → Prop) : ℕ :=
  ∑ n with A n, S.mult ρ n * weight S φ n

section Rank

variable [FiniteDimensional ℂ V] (S : Resolution G N) (φ : B →* G)
  (U : Submodule ℂ V) (stable : ∀ g, ∀ x ∈ U, ρ g x ∈ U)

theorem restriction_mult (n : N) :
    S.mult (ρ.subrepresentation U stable) n ≤ S.mult ρ n := by
  let f : (ρ.subrepresentation U stable).IntertwiningMap ρ := ⟨U.subtype,fun _ ↦ rfl⟩
  exact LinearMap.finrank_le_finrank_of_injective
    (post_inj (MonoidHom.id G) (S.action n) f Subtype.val_injective)

/-- An inequality suffices. Neither surjectivity of the restricted
evaluation nor an assertion about its whole kernel is used. -/
theorem weighted_bound [Fintype I] (A : N → Prop)
    (hs : ∀ n, S.mult (ρ.subrepresentation U stable) n ≠ 0 → weight S φ n ≠ 0 → A n)
    (e : V →ₗ[ℂ] Z) (he : ∀ g, e ∘ₗ ρ (φ g) = e)
    (x : I → V) (hi : LinearIndependent ℂ (e ∘ x)) (hm : ∀ i, x i ∈ U) :
    Fintype.card I ≤ ∑ n with A n, S.mult ρ n * weight S φ n := by
  let δ := ρ.subrepresentation U stable
  let g := δ.comp φ
  let u : I → U := fun i ↦ ⟨x i,hm i⟩
  let l := e.comp U.subtype
  have ho : ∀ p, l ∘ₗ g p = l := fun p ↦ LinearMap.ext fun y ↦ LinearMap.congr_fun (he p) y.val
  let q := Coinvariants.lift g l ho
  have hl : LinearIndependent ℂ (Coinvariants.mk g ∘ u) := by
    apply LinearIndependent.of_comp q
    have hh : q ∘ (Coinvariants.mk g ∘ u) = e ∘ x :=
      funext fun i ↦ Coinvariants.lift_mk g l ho (u i)
    rw [hh]
    exact hi
  refine hl.fintype_card_le_finrank.trans ?_
  change finrank ℂ (Coinvariants (δ.comp φ)) ≤ _
  rw [coinv_rank,S.induction]
  have hh : ∀ n ∈ Finset.univ, S.mult δ n * weight S φ n ≠ 0 → A n := by
    intro n _ h
    exact hs n (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  change (∑ n, S.mult δ n * weight S φ n) ≤ _
  rw [← Finset.sum_filter_of_ne hh]
  exact Finset.sum_le_sum fun n _ ↦ Nat.mul_le_mul_right _ (restriction_mult S U stable n)

end Rank

namespace Verma

variable (D : Verma σ τ) (ρ : Representation ℂ G V) (c : Basis K ℂ W) (k : K)

/-- The largest subspace whose coefficients are all in the indicated
highest weight span. This is defined without any real cell decomposition. -/
def source : Submodule ℂ V :=
  ⨅ f : V →ₗ[ℂ] ℂ, (basal c (Wall.right σ τ c k)).comap (D.coefficient ρ f).toLinearMap

theorem mem_source (x : V) :
    x ∈ D.source ρ c k ↔ ∀ f, D.coefficient ρ f x ∈ basal c (Wall.right σ τ c k) :=
  Submodule.mem_iInf _

theorem source_stable (g : G) : ∀ x ∈ D.source ρ c k, ρ g x ∈ D.source ρ c k := by
  intro x hx
  refine (D.mem_source ρ c k _).mpr fun f ↦ ?_
  rw [IntertwiningMap.isIntertwining]
  exact right_stable k g _ ((D.mem_source ρ c k _).mp hx f)

def cut := ρ.subrepresentation (D.source ρ c k) (D.source_stable ρ c k)

def into_highest [Finite J] (b : Basis J ℂ V) : Copies (D.cut ρ c k) (highest σ τ c k) :=
  (D.copies ρ b).sub _ _ (D.source_stable ρ c k) (right_stable k)
    fun j x hx ↦ (D.mem_source ρ c k x).mp hx (b.coord j)

/-- Every column outside the left span either kills x, or is killed
itself by averaging. This hypothesis will be proved on actual lifts. -/
def Measured (φ : B →* G) (x : V) : Prop :=
  ∀ y, ¬ reach σ c k y → D.test ρ c y x = 0 ∨ mean τ φ (c y) = 0

theorem lift [Fintype K] (φ : B →* G) (x : V) (m : D.Measured ρ c k φ x) :
    mean ρ φ x ∈ D.source ρ c k := by
  refine (D.mem_source _ _ _ _).mpr fun f ↦ ?_
  rw [mean_commutes,← c.sum_repr (D.coefficient ρ f x),map_sum]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  rw [map_smul]
  by_cases h : reach σ c k y
  · apply Submodule.smul_mem
    rw [mean_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ ↦
      right_stable k (φ s) _ (basic c (left_both h)))
  rcases m y h with hz | hz
  · change c.coord y _ • _ ∈ _
    rw [D.coordinate,hz,map_zero,zero_smul]
    exact Submodule.zero_mem _
  rw [hz,smul_zero]
  exact Submodule.zero_mem _

/-- Weighted form of the bound before the finite classical calculation
in JAMS Proposition 3.6. The set A may discard labels of weight zero. -/
theorem maximal_bound [Fintype I] [Fintype K] [Finite J]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (φ : B →* G) (b : Basis J ℂ V)
    (S : Resolution G N) (A : N → Prop)
    (hs : ∀ n, S.mult (highest σ τ c k) n ≠ 0 → weight S φ n ≠ 0 → A n)
    (e : V →ₗ[ℂ] Z) (he : ∀ g, e ∘ₗ ρ (φ g) = e) (x : I → V)
    (hi : LinearIndependent ℂ (e ∘ x)) (m : ∀ i, D.Measured ρ c k φ (x i)) :
    Fintype.card I ≤ ∑ n with A n, S.mult ρ n * weight S φ n := by
  refine weighted_bound S φ _ (D.source_stable ρ c k) A
    (fun n hn ↦ hs n ((D.into_highest ρ c k b).occurs S hn))
    e he (fun i ↦ mean ρ φ (x i)) ?_ (fun i ↦ D.lift ρ c k φ _ (m i))
  have hh : e ∘ (fun i ↦ mean ρ φ (x i)) = e ∘ x := funext fun i ↦ mean_fixed e he (x i)
  rw [hh]
  exact hi

/-- Permitted labels after discarding the terms of weight zero. -/
def Admissible (σ : Representation ℂ H W) (τ : Representation ℂ G W)
    (c : Basis K ℂ W) (k : K) (φ : B →* G) (S : Resolution G N) (A : N → Prop) : Prop :=
  ∀ n ∈ highFactors S σ τ c k, weight S φ n ≠ 0 → A n

theorem with_lifts (fin : Finite I) (fk : Finite K)
    (fv : FiniteDimensional ℂ V) (φ : B →* G)
    (S : Resolution G N) (A : N → Prop)
    (hs : Admissible σ τ c k φ S A)
    (e : V →ₗ[ℂ] Z) (he : ∀ g, e ∘ₗ ρ (φ g) = e) (z : I → Z)
    (hi : LinearIndependent ℂ z) (m : ∀ i, ∃ x, e x = z i ∧ D.Measured ρ c k φ x) :
    Nat.card I ≤ weightedSum ρ φ S A := by
  let : Fintype K := Fintype.ofFinite _
  have : FiniteDimensional ℂ W := Module.Finite.of_basis c
  let : Fintype I := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  choose x hx hm using m
  exact D.maximal_bound ρ c k φ (Module.finBasis ℂ V) S A hs e he x (by rw [show e ∘ x = z from funext hx]; exact hi) hm

end Verma
end BMSZ.Counting.Continuation.AV
