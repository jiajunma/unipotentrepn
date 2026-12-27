import CombUnipotent.Analysis.PrincipalModelMatrices

/-!
# Iwasawa coordinates from existence of the decomposition

An upper triangular matrix preserving the positive definite energy
has trivial AN component. Closedness of AN and compactness of K then
suffice for continuity of the inverse.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real BMSZ.Analysis.Positive

theorem size_zero (x : Quat) (h : size x = 0) : x = 0 := by
  unfold size at h
  have h₁ : ‖x.1‖ = 0 := by nlinarith [sq_nonneg ‖x.2‖]
  have h₂ : ‖x.2‖ = 0 := by nlinarith [sq_nonneg ‖x.1‖]
  exact Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂)

theorem isometric (t : ℝ) (x : Quat) (z : ℝ)
    (h : ∀ v, energy (diagonal t (n x z v)) = energy v) : t = 0 ∧ x = 0 ∧ z = 0 := by
  have h₁ := h (first e)
  rw [first_fixed,energy_first,size_e] at h₁
  have hd : diagonal t (first e) = first (exp t • e) := by simp [diagonal,first]
  rw [hd,energy_first,size_smul,size_e,mul_one] at h₁
  have ht : t = 0 := exp_injective (by rw [exp_zero]; nlinarith [exp_pos t])
  have h₂ := h last
  rw [image_last,ht,neg_zero,exp_zero,one_smul,one_smul] at h₂
  have hl : energy last = 1 := by simp [energy,last,size,e]
  rw [hl,energy,size_e] at h₂
  have hx := size_zero x (by linarith [size_nonneg x, size_nonneg (upper x z)])
  have hz := size_zero (upper x z) (by linarith [size_nonneg x,size_nonneg (upper x z)])
  exact ⟨ht,hx,by rw [← upper_re x z,hz]; rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}

structure Data (B K : Subgroup G) where
  act : G →* (Space →ₗ[ℝ] Space)
  compact : ∀ (k : K) x, energy (act k x) = energy x
  faithful : Function.Injective (fun b : B ↦ act b)
  orbit : Continuous (fun b : B ↦ act b last)
  param : RootSpace → B
  onto : Function.Surjective param
  cont : Continuous param
  matrix : ∀ t x z v, act (param ((t,x),z)) v = diagonal t (n x z v)
  closed : IsClosed (B : Set G)
  factor : ∀ g : G, ∃ b : B, ∃ k : K, g = b * (k : G)

namespace Data
variable (A : Data B K)

include A in
theorem intersection (b : B) (hk : (b : G) ∈ K) : b = 1 := by
  obtain ⟨⟨⟨t,x⟩,z⟩,rfl⟩ := A.onto b
  obtain ⟨rfl,rfl,rfl⟩ := isometric t x z (fun v ↦
    (congrArg energy (A.matrix t x z v)).symm.trans (A.compact ⟨_,hk⟩ v))
  apply A.faithful
  apply LinearMap.ext
  intro v
  simp [A.matrix,zero,diagonal]

def multiply (p : K × B) : G := (p.2 : G) * (p.1 : G)⁻¹

include A in
theorem bijective : Function.Bijective (multiply (K := K) (B := B)) := by
  constructor
  · rintro ⟨k,b⟩ ⟨l,c⟩ h
    change (b : G) * (k : G)⁻¹ = (c : G) * (l : G)⁻¹ at h
    have e : ((c⁻¹*b : B) : G) = ((l⁻¹*k : K) : G) := by
      have e := congrArg (fun g : G ↦ (c : G)⁻¹ * g * k) h
      simpa [mul_assoc] using e
    have h₁ : c⁻¹*b = 1 := A.intersection _ (e.symm ▸ (l⁻¹*k).property)
    have h₂ : l⁻¹*k = 1 := Subtype.ext (by rw [← e,h₁]; rfl)
    exact Prod.ext (inv_mul_eq_one.mp h₂).symm (inv_mul_eq_one.mp h₁).symm
  · intro g
    obtain ⟨b,k,rfl⟩ := A.factor g
    exact ⟨(k⁻¹,b),by simp [multiply]⟩

variable [IsTopologicalGroup G] [CompactSpace K]

include A in
theorem closed_map : IsClosedMap (multiply (K := K) (B := B)) := by
  intro s hs
  let f : K × G → K × G := fun p ↦ (p.1,p.2*(p.1 : G))
  let i : K × B → K × G := Prod.map id Subtype.val
  have hi : Topology.IsClosedEmbedding i :=
    Topology.IsClosedEmbedding.id.prodMap A.closed.isClosedEmbedding_subtypeVal
  have hf : Continuous f := continuous_fst.prodMk
    (continuous_snd.mul (continuous_subtypeVal.comp continuous_fst))
  have h : multiply '' s = Prod.snd '' (f ⁻¹' (i '' s)) := by
    ext g
    constructor
    · rintro ⟨⟨k,b⟩,hb,rfl⟩
      exact ⟨(k,multiply (k,b)),⟨(k,b),hb,by simp [f,i,multiply]⟩,rfl⟩
    · rintro ⟨⟨k,g⟩,⟨⟨l,b⟩,hb,h⟩,rfl⟩
      change (l,(b : G)) = (k,g*(k : G)) at h
      obtain ⟨rfl,e⟩ := Prod.mk.inj h
      exact ⟨(l,b),hb,by simp [multiply,e]⟩
  rw [h]
  exact isClosedMap_snd_of_compactSpace _ ((hi.isClosedMap _ hs).preimage hf)

def matrices : Matrices B K where
  split := (Equiv.ofBijective multiply A.bijective).toHomeomorphOfContinuousClosed
    (show Continuous (multiply (K := K) (B := B)) by unfold multiply; fun_prop) A.closed_map
  mul _ _ := rfl
  act := A.act
  compact := A.compact
  faithful := A.faithful
  orbit := A.orbit
  param := A.param
  onto := A.onto
  cont := A.cont
  matrix := A.matrix

end Data
end BMSZ.Analysis.Principal.Model.Witt
