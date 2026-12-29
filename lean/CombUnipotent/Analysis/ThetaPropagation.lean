import CombUnipotent.Analysis.ThetaPolynomial
import CombUnipotent.Analysis.ThetaFiltration
import CombUnipotent.Analysis.StarGenerationTransfer

/-!
# Propagation of a tensor polynomial identity

A tensor operator commuting with the whole group has a polynomial
relation on maps into the compact generating space. The common kernel
of the corresponding rank one tests is closed and group invariant.
It therefore contains every derivative of the generating space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap Polynomial Theory.GoodIntegral.Generation
open BMSZ.Analysis.SectionTen.Moment QuotientDual StarExact.Decay

variable {V E Y G K I : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup Y] [Module ℂ Y] [Group G] [Group K]

def rankKernel (T : Module.End ℂ (V →ₗ[ℂ] E)) : Submodule ℂ E where
  carrier := {x | ∀ L : Dual ℂ V, T (L.smulRight x) = 0}
  zero_mem' := by intro L; simp
  add_mem' := by
    intro x y hx hy L
    rw [show L.smulRight (x+y) = L.smulRight x + L.smulRight y by ext;simp [smul_add],
      map_add,hx L,hy L,add_zero]
  smul_mem' := by
    intro c x hx L
    rw [show L.smulRight (c • x) = c • L.smulRight x from
      LinearMap.ext fun v ↦ smul_comm (L v) c x,map_smul,hx L,smul_zero]

variable {T : Module.End ℂ (V →ₗ[ℂ] E)} {M : Submodule ℂ E}

theorem rank_kernel_iff [FiniteDimensional ℂ V] :
    M ≤ rankKernel T ↔ ∀ f ∈ maps V M, T f = 0 := by
  constructor
  · intro h f hf
    let e := finBasis ℂ V
    have he : (∑ i, (e.coord i).smulRight (f (e i))) = f := by
      ext v
      simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply,
        ← map_smul,← map_sum,e.sum_repr]
    have hz (i) : T ((e.coord i).smulRight (f (e i))) = 0 :=
      h (mem_maps.mp hf (e i)) (e.coord i)
    rw [← he,map_sum]
    exact Finset.sum_eq_zero (fun i _ ↦ hz i)
  intro h x hx L
  exact h _ (mem_maps.mpr fun v ↦ M.smul_mem (L v) hx)

theorem rank_kernel_stable {s : G →* Module.End ℂ V} {r : G →* Module.End ℂ E}
    (h : ∀ g, Commute T (homAction s r g)) (g : G) (x : E) (hx : x ∈ rankKernel T) :
    r g x ∈ rankKernel T := by
  intro L
  have he : L.smulRight (r g x) = homAction s r g ((L.comp (s g)).smulRight x) := by
    ext v
    rw [homAction_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,
      LinearMap.comp_apply,map_smul]
    have hh : s g (s g⁻¹ v) = v := by
      change (s g * s g⁻¹) v = v
      rw [← map_mul,mul_inv_cancel,map_one];rfl
    rw [hh]
  rw [he,show T (homAction s r g _) = homAction s r g (T _) from
    DFunLike.congr_fun (h g).eq _,hx _,map_zero]

variable [TopologicalSpace E]

def Pointwise (T : Module.End ℂ (V →ₗ[ℂ] E)) : Prop :=
  ∀ f : E → (V →ₗ[ℂ] E), (∀ v, Continuous fun x ↦ f x v) →
    ∀ v, Continuous fun x ↦ T (f x) v

variable [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E]

omit [T2Space E] in
theorem Pointwise.polynomial (ht : Pointwise T) (p : Polynomial ℂ) :
    Pointwise (aeval T p) := by
  have hp (n : ℕ) : Pointwise (T^n) := by
    induction n with
    | zero => rw [pow_zero];exact fun _ h ↦ h
    | succ n ih =>
      rw [pow_succ']
      exact fun f hf ↦ ht (fun x ↦ (T^n) (f x)) (ih f hf)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact fun f hf v ↦ (hp f hf v).add (hq f hf v)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow]
    intro f hf v
    simp only [mul_apply_eq_comp,Module.algebraMap_end_apply,LinearMap.smul_apply]
    exact continuous_const.smul (hp n f hf v)

omit [IsTopologicalAddGroup E] in
theorem Pointwise.closed (ht : Pointwise T) : IsClosed (rankKernel T : Set E) := by
  have h : (rankKernel T : Set E) = {x | ∀ (L : Dual ℂ V) (v : V),
      T (L.smulRight x) v = 0} := by
    ext x
    exact ⟨fun hx L v ↦ DFunLike.congr_fun (hx L) v,
      fun hx L ↦ LinearMap.ext (hx L)⟩
  rw [h]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun L ↦ isClosed_iInter fun v ↦
    isClosed_eq (ht (fun x ↦ L.smulRight x) ?_ v) continuous_const
  exact fun w ↦ continuous_const.smul continuous_id

variable [Fintype I] [FiniteDimensional ℂ V] {π : G →* (E →L[ℂ] E)}
  {P : Paths Y G I} (D : Differential P π)
  {s : G →* Module.End ℂ V} {i : K →* G}

theorem propagate (ht : Pointwise T)
    (h : ∀ g, Commute T (homAction s (action (MonoidHom.id G) π) g))
    (hm : ∀ f ∈ maps V M, T f = 0) (n : ℕ) :
    ∀ f ∈ maps V (spaces D.act M n), T f = 0 := by
  apply rank_kernel_iff.mp
  have hs : ∀ g x, x ∈ rankKernel T → π g x ∈ rankKernel T := rank_kernel_stable h
  have hb := D.stable ht.closed hs
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    cases n with
    | zero => exact rank_kernel_iff.mpr hm
    | succ n =>
      apply rise_le ih
      intro a x hx
      rw [Differential.act_apply]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hb j x (ih hx))

theorem finite_relation (ha : FiniteTypes (action i π)) (ht : Pointwise T)
    (h : ∀ g, Commute T (homAction s (action (MonoidHom.id G) π) g))
    [FiniteDimensional ℂ M] (hm : Preserves i π M)
    (hg : ∀ x ∈ finiteSpace i π, ∃ n, x ∈ spaces D.act M n) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ f ∈ maps V (finiteSpace i π), aeval T p f = 0 := by
  obtain ⟨R,hr,hle,hs⟩ := ha.saturate_hom (s.comp i) M hm
  have hk (k) : homAction (s.comp i) (action i π) k =
      homAction s (action (MonoidHom.id G) π) (i k) := by
    ext f v
    simp only [homAction_apply,action_apply,MonoidHom.comp_apply,map_inv,MonoidHom.id_apply]
  obtain ⟨p,hp,he⟩ := annihilator T R (hs T (fun k ↦ (hk k).symm ▸ h (i k)))
  have hc (g) : Commute (aeval T p) (homAction s (action (MonoidHom.id G) π) g) := by
    symm
    change _ * _ = _ * _
    apply LinearMap.ext
    intro x
    exact eval_intertwine (homAction s (action (MonoidHom.id G) π) g) (M := ⊤) (A := T) (B := T) (fun _ _ ↦ Submodule.mem_top)
      (fun y _ ↦ DFunLike.congr_fun (h g).symm.eq y) p (Submodule.mem_top)
  refine ⟨p,hp,rank_kernel_iff.mp ?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := hg x hx
  exact (rank_kernel_iff.mpr
    (propagate D (ht.polynomial p) hc (fun f hf ↦ he _ (hle hf)) n)) hn

end BMSZ.Analysis.SectionTen.HarishChandra
