import CombUnipotent.Orbit.WittSignature
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear maps intertwining real or quaternionic structures

We average a retraction and then increase the rank of a commuting map
until it is injective or surjective. This is the existence argument
for the choices of S in Appendix A.
-/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module Hermitian
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {q : Bool} {I : U →ₗ⋆[ℂ] U} {J : V →ₗ⋆[ℂ] V}
  {K : W →ₗ⋆[ℂ] W} {S : Submodule ℂ V}

def jsign (q : Bool) : ℂ := if q then -1 else 1

@[simp] theorem jsign_sq (q : Bool) : jsign q * jsign q = 1 := by cases q <;> simp [jsign]
@[simp] theorem jsign_conj (q : Bool) : conj (jsign q) = jsign q := by cases q <;> simp [jsign]

def JSquare (q : Bool) (J : V →ₗ⋆[ℂ] V) := ∀ v, J (J v) = jsign q • v

def Intertwines (J : V →ₗ⋆[ℂ] V) (K : W →ₗ⋆[ℂ] W) (f : V →ₗ[ℂ] W) :=
  ∀ v, K (f v) = f (J v)

theorem JSquare.surjective (h : JSquare q J) : Function.Surjective J :=
  fun v ↦ ⟨J (jsign q • v),by rw [h,smul_smul,jsign_sq,one_smul]⟩

theorem JSquare.injective (h : JSquare q J) : Function.Injective J := by
  intro x y hxy
  have he := congrArg J hxy
  rw [h,h] at he
  exact smul_right_injective _ (left_ne_zero_of_mul_eq_one (jsign_sq q)) he

def Hermitian.Stable.op (hs : Stable J S) : S →ₗ⋆[ℂ] S :=
  (J.comp S.subtype).codRestrict S (fun x ↦ hs _ x.property)

theorem JSquare.restrict (h : JSquare q J) (hs : Stable J S) : JSquare q hs.op :=
  fun x ↦ Subtype.ext (h x)

theorem Intertwines.comp {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    (hg : Intertwines J K g) (hf : Intertwines I J f) : Intertwines I K (g.comp f) := by
  intro x
  rw [comp_apply,hg,hf,comp_apply]

theorem Intertwines.ker {f : V →ₗ[ℂ] W} (hf : Intertwines J K f) :
    Stable J (LinearMap.ker f) := by
  intro x hx
  rw [mem_ker,← hf,mem_ker.mp hx,map_zero]

theorem Intertwines.image {f : V →ₗ[ℂ] W} (hf : Intertwines J K f) (hs : Stable J S) :
    Stable K (S.map f) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨J x,hs _ hx,(hf x).symm⟩

def doubleReal (q : Bool) (J : V →ₗ⋆[ℂ] V) (K : W →ₗ⋆[ℂ] W) (f : V →ₗ[ℂ] W) : V →ₗ[ℂ] W :=
  f + jsign q • K.comp (f.comp J)

theorem doubleReal_apply (f : V →ₗ[ℂ] W) (v : V) :
    doubleReal q J K f v = f v + jsign q • K (f (J v)) := rfl

theorem doubleReal_comm (h : JSquare q J) (g : JSquare q K) (f : V →ₗ[ℂ] W) :
    Intertwines J K (doubleReal q J K f) := by
  intro x
  rw [doubleReal_apply,map_add,map_smulₛₗ,jsign_conj,g,smul_smul,jsign_sq,one_smul,
    doubleReal_apply,h,map_smul,map_smulₛₗ,jsign_conj,smul_smul,jsign_sq,one_smul,add_comm]

theorem JSquare.projection (h : JSquare q J) (hs : Stable J S) :
    ∃ p : Module.End ℂ V, Intertwines J J p ∧ (∀ x, p x ∈ S) ∧ ∀ x ∈ S, p x = x := by
  obtain ⟨T,ht⟩ := S.exists_isCompl
  let f := S.projection T ht
  refine ⟨(2 : ℂ)⁻¹ • doubleReal q J J f,?_,?_,?_⟩
  · intro x
    rw [LinearMap.smul_apply,map_smulₛₗ,map_inv₀,map_ofNat,doubleReal_comm h h f,LinearMap.smul_apply]
  · have hh (v : V) : f v ∈ S := (S.projectionOnto T ht v).property
    exact fun v ↦ S.smul_mem _ (S.add_mem (hh v) (S.smul_mem _ (hs _ (hh (J v)))))
  · intro x hx
    have hh (v : V) (hv : v ∈ S) : f v = v := Submodule.projection_apply_left ht ⟨v,hv⟩
    rw [LinearMap.smul_apply,doubleReal_apply,hh x hx,hh _ (hs _ hx),h,smul_smul,
      jsign_sq,one_smul,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem JSquare.move (h : JSquare q J) (g : JSquare q K) {x : V} (hx : x ≠ 0)
    {T : Submodule ℂ W} (ht : T ≠ ⊤) :
    ∃ f : V →ₗ[ℂ] W, Intertwines J K f ∧ f x ∉ T := by
  obtain ⟨y,hy⟩ : ∃ y, y ∉ T := by
    by_contra! hn
    exact ht (top_unique fun y _ ↦ hn y)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let f := φ.smulRight y
  have hf : f x = y := by rw [show f = φ.smulRight y from rfl,smulRight_apply,hφ,one_smul]
  by_contra! hn
  have h₁ := hn _ (doubleReal_comm h g f)
  have h₂ := hn _ (doubleReal_comm h g (Complex.I • f))
  have he := T.sub_mem h₁ (T.smul_mem Complex.I h₂)
  have hid : doubleReal q J K f x - Complex.I • doubleReal q J K (Complex.I • f) x =
      (2 : ℂ) • y := by
    simp only [doubleReal_apply,LinearMap.smul_apply,hf,map_smulₛₗ,Complex.conj_I,smul_add,
      smul_smul,Complex.I_mul_I]
    rw [mul_left_comm Complex.I, mul_neg,Complex.I_mul_I,neg_neg,mul_one]
    module
  rw [hid,T.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)] at he
  exact hy he


variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem JSquare.maximal (h : JSquare q J) (g : JSquare q K) :
    ∃ f : V →ₗ[ℂ] W, Intertwines J K f ∧ (ker f = ⊥ ∨ range f = ⊤) := by
  classical
  let p (n : ℕ) := ∃ f : V →ₗ[ℂ] W, Intertwines J K f ∧ finrank ℂ (range f) = n
  have hz : p 0 := ⟨0,fun x ↦ map_zero K,by rw [range_zero,finrank_bot]⟩
  obtain ⟨f,hf,he⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le (finrank ℂ W)) hz
  refine ⟨f,hf,?_⟩
  by_contra! hn
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn.1
  obtain ⟨l,hl,hout⟩ := h.move g hne hn.2
  obtain ⟨r,hr,hin,hfix⟩ := h.projection hf.ker
  let a := f + l.comp r
  have ha : Intertwines J K a := by
    intro v
    simp only [a,LinearMap.add_apply,map_add,comp_apply]
    rw [hf,hl,hr]
  have hlt : range f < range a := by
    apply lt_of_le_not_ge
    · rintro _ ⟨v,rfl⟩
      refine ⟨v - r v,?_⟩
      simp [a,mem_ker.mp (hin v),hfix _ (hin v)]
    · intro hle
      exact hout (hle (show l x ∈ range a from ⟨x,by simp [a,mem_ker.mp hx,hfix _ hx]⟩))
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
    (he.symm ▸ Nat.le_findGreatest (P := p) (Submodule.finrank_le (range a)) ⟨a,ha,rfl⟩)

theorem JSquare.embedding (h : JSquare q J) (g : JSquare q K) (hd : finrank ℂ V ≤ finrank ℂ W) :
    ∃ f : V →ₗ[ℂ] W, Intertwines J K f ∧ Function.Injective f := by
  obtain ⟨f,hf,he⟩ := h.maximal g
  refine ⟨f,hf,ker_eq_bot.mp (he.elim id ?_)⟩
  intro ht
  have hh := f.finrank_range_add_finrank_ker
  rw [ht,finrank_top] at hh
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem JSquare.equiv (h : JSquare q J) (g : JSquare q K) (hd : finrank ℂ V = finrank ℂ W) :
    ∃ e : V ≃ₗ[ℂ] W, Intertwines J K e.toLinearMap := by
  obtain ⟨f,hf,hi⟩ := h.embedding g hd.le
  exact ⟨LinearEquiv.ofBijective f ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,hf⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem JSquare.complement (h : JSquare q J) (hs : Stable J S) :
    ∃ T : Submodule ℂ V, Stable J T ∧ IsCompl S T := by
  obtain ⟨p,hp,him,hfix⟩ := h.projection hs
  refine ⟨ker p,hp.ker,Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr (top_unique ?_)⟩
  · intro x hx hy
    exact (hfix x hx).symm.trans (mem_ker.mp hy)
  · intro x _
    exact Submodule.mem_sup.mpr ⟨p x,him _,x - p x,
      mem_ker.mpr (by rw [map_sub,hfix _ (him _),sub_self]),add_sub_cancel _ _⟩

end BMSZ.Orbit
