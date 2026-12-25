import CombUnipotent.Orbit.Rank

/-!
# The nilpotent block in Appendix A

Write A = -S* in (A.4). The first kernel is computed before introducing
any form. Powers from the second onwards factor through the middle space.
-/

noncomputable section

namespace BMSZ.Orbit

open LinearMap Module

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The maps in the order of the blocks E, V₀, E' of (A.2). -/
structure Parabolic (U V W : Type*) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] where
  N : Module.End ℂ V
  A : V →ₗ[ℂ] U
  S : W →ₗ[ℂ] V
  T : W →ₗ[ℂ] U

namespace Parabolic

variable (P : Parabolic U V W)

/-- X₀ + Y_{S,T}. -/
def block : Module.End ℂ (U × V × W) where
  toFun x := (P.A x.2.1 + P.T x.2.2,P.N x.2.1 + P.S x.2.2,0)
  map_add' := by
    intros
    simp only [Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,map_add,add_zero]
    simp [add_add_add_comm]
  map_smul' := by intros; simp [smul_add]

@[simp] theorem block_apply (x : U × V × W) :
    P.block x = (P.A x.2.1 + P.T x.2.2,P.N x.2.1 + P.S x.2.2,0) := rfl

def middle : U × V × W →ₗ[ℂ] V where
  toFun x := P.N x.2.1 + P.S x.2.2
  map_add' := by
    intros
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    simp [add_add_add_comm]
  map_smul' := by intros; simp [smul_add]

def columnMap : V →ₗ[ℂ] U × V × W := P.A.prod (P.N.prod 0)

@[simp] theorem middle_apply (x : U × V × W) :
    P.middle x = P.N x.2.1 + P.S x.2.2 := rfl

@[simp] theorem columnMap_apply (v : V) : P.columnMap v = (P.A v,P.N v,0) := rfl

/-- The part of the old kernel left in the new one. -/
def residual := ker P.N ⊓ ker P.A

/-- Radical of the form on the unpaired directions in (A.8). -/
def topKernel := ker P.S ⊓ ker P.T

theorem range_middle : range P.middle = range P.N ⊔ range P.S := by
  ext y
  rw [Submodule.mem_sup]
  exact ⟨fun ⟨x,hx⟩ ↦ ⟨_,⟨x.2.1,rfl⟩,_,⟨x.2.2,rfl⟩,hx⟩,
    fun ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,he⟩ ↦ ⟨(0,v,w),he⟩⟩

theorem ker_columnMap : ker P.columnMap = P.residual := by
  ext v
  simp [residual,Prod.ext_iff,and_comm]

theorem block_columnMap (v : V) : P.block (P.columnMap v) = P.columnMap (P.N v) := by simp

theorem block_pow (i : ℕ) :
    P.block ^ (i+2) = P.columnMap.comp ((P.N ^ i).comp P.middle) := by
  induction i with
  | zero =>
    ext x <;> simp [pow_two,Module.End.mul_eq_comp]
  | succ i ih =>
    rw [pow_succ',ih]
    ext x <;> simp only [Module.End.mul_eq_comp,comp_apply,block_columnMap,pow_succ' P.N i]

theorem block_nilpotent (hn : IsNilpotent P.N) : IsNilpotent P.block := by
  obtain ⟨i,hi⟩ := hn
  exact ⟨i+2,by rw [P.block_pow,hi]; simp⟩

/-- These two disjointness conditions follow from (A.7) and the extension
in (A.8). In (A.11) the second is automatic since T vanishes. -/
structure Split : Prop where
  images : Disjoint (range P.N) (range P.S)
  top : Disjoint ((ker P.N).map P.A) ((ker P.S).map P.T)

variable {P}

theorem Split.mem_ker (h : P.Split) (x : U × V × W) :
    x ∈ ker P.block ↔ x.2.1 ∈ P.residual ∧ x.2.2 ∈ P.topKernel := by
  simp only [LinearMap.mem_ker,block_apply,residual,topKernel,Submodule.mem_inf,Prod.ext_iff,Prod.fst_zero,
    Prod.snd_zero,and_true]
  constructor
  · rintro ⟨ha,hn⟩
    have hv : P.N x.2.1 = 0 := Submodule.disjoint_def.mp h.images _
      ⟨x.2.1,rfl⟩ ⟨-x.2.2,by rw [map_neg,← eq_neg_of_add_eq_zero_left hn]⟩
    have hw : P.S x.2.2 = 0 := by rwa [hv,zero_add] at hn
    have hu : P.A x.2.1 = 0 := Submodule.disjoint_def.mp h.top _
      ⟨x.2.1,hv,rfl⟩ ⟨-x.2.2,Submodule.neg_mem _ hw,by rw [map_neg,← eq_neg_of_add_eq_zero_left ha]⟩
    exact ⟨⟨hv,hu⟩,hw,by rwa [hu,zero_add] at ha⟩
  · rintro ⟨⟨hv,hu⟩,hw,ht⟩; rw [hv,hu,hw,ht,add_zero]; simp

/-- A direct description of the full kernel in both size ranges. -/
def Split.kernelEquiv (h : P.Split) : ker P.block ≃ₗ[ℂ] U × P.residual × P.topKernel where
  toFun x := (x.val.1,⟨_,((h.mem_ker _).mp x.prop).1⟩,⟨_,((h.mem_ker _).mp x.prop).2⟩)
  invFun x := ⟨(x.1,x.2.1.val,x.2.2.val),(h.mem_ker _).mpr ⟨x.2.1.prop,x.2.2.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Split.column_one (h : P.Split) :
    finrank ℂ (ker P.block) = finrank ℂ U + (finrank ℂ P.residual + finrank ℂ P.topKernel) := by
  rw [h.kernelEquiv.finrank_eq,finrank_prod,finrank_prod]

omit [FiniteDimensional ℂ W] in
theorem dim_image (M : Submodule ℂ V) (f : V →ₗ[ℂ] W) :
    finrank ℂ (M.map f) + finrank ℂ (ker f ⊓ M : Submodule ℂ V) = finrank ℂ M := by
  have hh := (f.domRestrict M).finrank_range_add_finrank_ker
  have hc : (ker f).comap M.subtype = (ker f ⊓ M).comap M.subtype := by
    ext x
    exact ⟨fun hx ↦ ⟨hx,x.property⟩,fun hx ↦ hx.1⟩
  rw [ker_domRestrict,hc,(Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq,
    range_domRestrict] at hh
  exact hh

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem rank_two (P : Parabolic U V W) :
    powerRank P.block 2 + finrank ℂ (P.residual ⊓ range P.middle : Submodule ℂ V) =
      finrank ℂ (range P.middle) := by
  have hh := dim_image (range P.middle) P.columnMap
  rw [ker_columnMap] at hh
  rw [powerRank,P.block_pow 0,range_comp,pow_zero]
  exact hh

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem rank_higher (P : Parabolic U V W)
    (hs : range P.middle ⊔ ker P.N = ⊤) (hi : Disjoint P.residual (range P.N)) (i : ℕ) :
    powerRank P.block (i+3) = powerRank P.N (i+1) := by
  have ha : (range P.middle).map (P.N^(i+1)) = range (P.N^(i+1)) := by
    apply Submodule.map_eq_range_iff.mpr
    apply codisjoint_iff.mpr
    refine top_unique (hs ▸ ?_ : ⊤ ≤ _)
    exact sup_le_sup_left (ker_le_ker_comp P.N (P.N^i)) _
  have hd := hi.mono_right (show range (P.N^(i+1)) ≤ range P.N by
    rw [pow_succ',Module.End.mul_eq_comp]; exact range_comp_le_range _ _)
  have hh := dim_image (range (P.N^(i+1))) P.columnMap
  rw [ker_columnMap,hd.eq_bot,finrank_bot,add_zero] at hh
  rw [powerRank,P.block_pow (i+1),range_comp,range_comp,ha]
  exact hh

end Parabolic
end BMSZ.Orbit
