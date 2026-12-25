import CombUnipotent.Orbit.RowModel
import CombUnipotent.Orbit.FixedComplement

/-! # Constructing every representative of (A.8) -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap Analysis SYD
open scoped ComplexConjugate

variable {U V W M : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ M]

theorem RegularForm.of_dim {o : Bool} {B : LinearMap.BilinForm ℂ V} {F : Submodule ℂ V}
    (he : finrank ℂ (radical B F) = if o then 0 else finrank ℂ F % 2) :
    RegularForm o B F := by
  by_cases h : finrank ℂ (radical B F) = 0
  · left
    apply BilinForm.Nondegenerate.ofSeparatingRight
    intro x hx
    have hm : x.val ∈ radical B F := ⟨x.prop,fun y hy ↦ hx ⟨y,hy⟩⟩
    rw [Submodule.finrank_eq_zero.mp h] at hm
    exact Subtype.ext hm
  · split at he
    · contradiction
    · exact .inr ⟨by simp_all, Nat.odd_iff.mpr (by omega),by omega⟩

namespace Parabolic

variable {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {s : Kind}
  {A : V →ₗ[ℂ] U} {T : W →ₗ[ℂ] U} {l : ℕ}

namespace WittData

variable (Z : WittData C D H)

include Z

theorem dim_free (hn : RealElement C N) (ha : ker N ⊔ ker A = ⊤) (hi : ker N ⊓ ker A = ⊥) :
    finrank ℂ (ker (offDiagonal C D A)) = finrank ℂ U - finrank ℂ (ker N) := by
  let P := assemble C D N A (0 : W →ₗ[ℂ] U)
  have h : P.Compatible C D := Z.compatible hn.skew (by simp)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (range P.N) (range P.S)
  have hdi : Disjoint (range P.N) (range P.S) := Z.images hn.skew ha
  have hb : P.residual = ⊥ := hi
  rw [← range_middle,hdi.eq_bot,h.range_middle,hb,
    BilinForm.finrank_orthogonal C.nondegenerate,finrank_bot] at hr
  have h₁ := P.N.finrank_range_add_finrank_ker
  have h₂ := P.S.finrank_range_add_finrank_ker
  rw [Z.dim] at h₂
  change finrank ℂ (ker P.S) = finrank ℂ U - finrank ℂ (ker P.N)
  omega

/-- The form on ker S is the pullback of a classical space of the dual
type. Its corank is one exactly in the odd alternating case. -/
theorem corner_form (hs : RowType C s 0) (hn : RealElement C N)
    (ha : Intertwines C.J Z.left A) (Y : ClassicalSpace M) (hy : RowType Y s.dual 0)
    (hd : finrank ℂ M + (if orthogonal s then finrank ℂ (ker (offDiagonal C D A)) % 2
      else 0) = finrank ℂ (ker (offDiagonal C D A)))
    (hq : quaternionic s → finrank ℂ (ker (offDiagonal C D A)) % 2 = 0) :
    ∃ (T : W →ₗ[ℂ] U) (f : W →ₗ[ℂ] M),
      Intertwines Z.right Z.left T ∧ Intertwines Z.right Y.J f ∧
      (ker (offDiagonal C D A)).map f = ⊤ ∧ (∀ x y, D (T x) y = Y.B (f x) (f y)) ∧
      (assemble C D N A T).Compatible C D ∧ (assemble C D N A T).Extended ∧
      RegularForm (!orthogonal s) ((assemble C D N A T).corner D) (ker (offDiagonal C D A)) := by
  have hj : JSquare (quaternionic s) Y.J := JSquare.of_classical
    (by rw [hy.square,quaternionic_dual]; rfl)
  obtain ⟨f,hf,ht,hm⟩ := (Z.right_sq hs).onto hj (Z.off_real ha).ker (by omega) (by
    intro h; specialize hq h; split at hd <;> omega)
  obtain ⟨T,hT,he⟩ := Z.corner_exists hs (BilinForm.comp Y.B f f) (by
    intro x y
    simp only [BilinForm.comp_apply,← hf x,← hf y,Y.B_J])
  change ∀ x y, D (T x) y = Y.B (f x) (f y) at he
  have hker : ker T = ker f := by
    ext x
    rw [mem_ker,mem_ker]
    constructor
    · intro hx
      apply Y.nondegenerate.1
      intro y
      obtain ⟨w,_,rfl⟩ := show y ∈ (ker (offDiagonal C D A)).map f by rw [hm]; trivial
      rw [← he,hx,map_zero,LinearMap.zero_apply]
    · intro hx
      apply Z.perfect
      intro y
      rw [he,hx,map_zero,LinearMap.zero_apply]
  have hc : (assemble C D N A T).Compatible C D := Z.compatible hn.skew (by
    intro x y
    have hs' : Y.ε = -C.ε := by
      rw [hy.sign,hs.sign,orthogonal_dual]
      cases orthogonal s <;> simp
    rw [he,he,Y.B_swap (f y) (f x),hs',neg_mul,neg_add_cancel])
  have hx : (assemble C D N A T).Extended := by
    change ker (offDiagonal C D A) ⊔ ker T = ⊤
    rwa [hker]
  refine ⟨T,f,hT,hf,hm,he,hc,hx,RegularForm.of_dim ?_⟩
  let P := assemble C D N A T
  change finrank ℂ (radical (P.corner D) (ker P.S)) = _
  rw [hc.corner_radical hx,topKernel]
  change finrank ℂ (ker (offDiagonal C D A) ⊓ ker T : Submodule ℂ W) = _
  rw [hker,inf_comm]
  have hi := dim_image (ker (offDiagonal C D A)) f
  rw [hm,finrank_top] at hi
  cases ho : orthogonal s <;> simp only [ho,Bool.not_true,Bool.not_false,↓reduceIte,
    Bool.false_eq_true] at hd ⊢ <;> omega

end WittData

/-- Existence in the matrix locus of (A.8) or (A.11) in fixed coordinates. -/
def RealizesIn (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) (s : Kind) (l : ℕ)
    (L : Submodule ℂ V) (p : Point) : Prop :=
  ∃ (A : V →ₗ[ℂ] U) (T : W →ₗ[ℂ] U)
    (h : (assemble C D N A T).WittBlock C D (orthogonal s) H),
      range (offDiagonal C D A) ≤ L ∧ point (h.target.read (l+2)) = p

abbrev Realizes (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) (s : Kind) (l : ℕ) :=
  RealizesIn C D H N s l ⊤

namespace WittData
variable (Z : WittData C D H)

include Z

/-- For a fixed S the whole family is obtained by varying only T. -/
theorem large_with (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hp : Permitted s (finrank ℂ U) (hn.read l)) {z : Signs}
    (hz : z ∈ choices s (finrank ℂ U) (hn.read l)) (hk : rows (hn.read l) ≤ finrank ℂ U)
    (hA : Intertwines C.J Z.left A) (ha : ker N ⊔ ker A = ⊤) (hi : ker N ⊓ ker A = ⊥) :
    ∃ (T : W →ₗ[ℂ] U) (h : (assemble C D N A T).WittBlock C D (orthogonal s) H),
      point (h.target.read (l+2)) = point (term s (finrank ℂ U) (hn.read l) z) := by
  have hrow : rows (hn.read l) = finrank ℂ (ker N) := by
    rw [← first_cols,(hn.read_columns he).first_eq]
  have hd := Z.dim_free hn ha hi
  rw [← hrow] at hd
  obtain ⟨hok,hm⟩ := hp.corner_size hz hk
  let Y := (RowModel.model s.dual z).space
  have hy : RowType Y s.dual 0 := RowModel.type _ _
  obtain ⟨T,f,hT,hf,ht,hb,hc,hx,hr⟩ := Z.corner_form hs hn hA Y hy
    (by rw [RowModel.dimension hok,hd]; exact hm)
    (by intro hq; obtain ⟨_,_⟩ := hp.parity hq; omega)
  have hrep : (assemble C D N A T).Representative C D (orthogonal s) :=
    ⟨hc,hs.sign,Z.images hn.skew ha,.inl ⟨hi,hx,hr⟩⟩
  have h := Z.realize hn hA hT hrep
  refine ⟨T,h,h.read_of_indices hs he hp.positive hz ⟨?_,fun h' ↦ (h' hk).elim⟩⟩
  intro _ _
  have hd' : Y.d = -C.d := by
    have h₁ := hy.dot
    have h₂ := hs.dot
    rw [pow_zero,mul_one,oddFree_dual] at h₁
    rw [pow_zero,mul_one] at h₂
    rw [h₁,h₂]; cases oddFree s <;> simp
  exact (RowModel.signature hok) ▸ h.corner_lower Z hd' hf ht hb

theorem large_in (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hp : Permitted s (finrank ℂ U) (hn.read l)) {z : Signs}
    (hz : z ∈ choices s (finrank ℂ U) (hn.read l)) (hk : rows (hn.read l) ≤ finrank ℂ U)
    {L : Submodule ℂ V} (hL : Slice C N L) :
    RealizesIn C D H N s l L (point (term s (finrank ℂ U) (hn.read l) z)) := by
  have hrow : rows (hn.read l) = finrank ℂ (ker N) := by
    rw [← first_cols,(hn.read_columns he).first_eq]
  obtain ⟨A,hA,ha,hi,hL',_⟩ := Z.choose_map hs hn hL (JSquare.stable_bot _) bot_le (by omega)
  obtain ⟨T,h,ht⟩ := Z.large_with hs hn he hp hz hk hA ha hi
  exact ⟨A,T,h,hL',ht⟩

end WittData
end Parabolic
end BMSZ.Orbit
