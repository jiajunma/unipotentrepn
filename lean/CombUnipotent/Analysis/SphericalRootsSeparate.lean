import CombUnipotent.Analysis.SphericalRootsLongest

/-! # Transversality of the two new simple blocks to a suffix -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Bruhat

variable {R : Signature} {m n k l r : ℕ}
  {H B : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B]
  {K : Subgroup H} {T : Frame R r K B}

namespace Probe

def scale (t : Coord l) : Coord l →L[ℝ] Coord l :=
  ContinuousLinearMap.pi (fun i ↦ exp (-t i) • ContinuousLinearMap.proj i)

theorem ker (P : Probe T (Coord l)) (t : Coord l) (g : H)
    (h : ∀ x, g * P.f x * g⁻¹ = P.f (dilate t x)) {x : Coord l} (hx : P.D x = 0) :
    P.D (dilate t x) = 0 := by
  have he : (P.conj g).f = (P.param (scale t)).f := funext h
  have hd := (P.conj g).deriv
  rw [he] at hd
  have hv := hd.hasFDerivAt.unique (P.param (scale t)).deriv.hasFDerivAt
  change (P.param (scale t)).D x = 0
  rw [← hv]
  simp only [conj,ContinuousLinearMap.comp_apply,hx,map_zero]

end Probe

namespace Raw

def split (l m k : ℕ) : Coord (l+(m+k)) →L[ℝ] Coord l × Shell.Space m k where
  toFun := Word.partition l m k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_partition l m k

def front (l m k : ℕ) := (ContinuousLinearMap.snd ℝ _ _).comp (split l m k)

def back (l m k : ℕ) := (ContinuousLinearMap.fst ℝ _ _).comp (split l m k)

def cancel (L : Coord (l+(m+k))) (c : ℝ) (x : Coord (l+(m+k))) :=
  dilate L x - exp (-c) • x

theorem front_zero (v : Coord l) (c : ℝ) (x : Coord (l+(m+k))) :
    let L := (Word.partition l m k).symm (v,fun _ ↦ c,fun _ ↦ 2*c)
    front l m k (cancel L c (cancel L (2*c) x)) = 0 := by
  intro L
  have he (y : Coord (l+(m+k))) : front l m k (dilate L y) =
      Shell.shrink c (front l m k y) :=
    congrArg Prod.snd (part_scale l m k v c y)
  simp only [cancel,map_sub,map_smul,he]
  apply Prod.ext
  · funext i
    simp [Shell.shrink,dilate]
  · funext i
    simp [Shell.shrink,dilate]

theorem back_ker (v : Coord l) (c : ℝ) (hv : ∀ i, v i < 0) (hc : 0 < c)
    (x : Coord (l+(m+k))) :
    let L := (Word.partition l m k).symm (v,fun _ ↦ c,fun _ ↦ 2*c)
    back l m k (cancel L c x) = 0 → back l m k x = 0 := by
  intro L h
  have he : back l m k (dilate L x) = dilate v (back l m k x) :=
    congrArg Prod.fst (part_scale l m k v c x)
  rw [cancel,map_sub,he,map_smul] at h
  funext i
  have hh : exp (-v i) * back l m k x i - exp (-c) * back l m k x i = 0 := congrFun h i
  rw [← sub_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr
    (exp_injective.ne (neg_injective.ne ((hv i).trans hc).ne)))

theorem separate (P : Probe T (Coord (l+(m+k)))) (v : Coord l) (c : ℝ)
    (hv : ∀ i, v i < 0) (hc : 0 < c)
    (g : H) (hg : ∀ x, g * P.f x * g⁻¹ =
      P.f (dilate ((Word.partition l m k).symm (v,fun _ ↦ c,fun _ ↦ 2*c)) x))
    (hf : ∀ x, P.D x = 0 → front l m k x = 0 → back l m k x = 0)
    (hb : ∀ x, P.D x = 0 → back l m k x = 0 → front l m k x = 0) :
    Function.Injective P.D := by
  let L := (Word.partition l m k).symm (v,fun _ ↦ c,fun _ ↦ 2*c)
  have hz (b : ℝ) (x) (hx : P.D x = 0) : P.D (cancel L b x) = 0 := by
    rw [cancel,map_sub,map_smul,hx,P.ker L g hg hx,smul_zero,sub_zero]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hh := hf _ (hz c _ (hz (2*c) x hx)) (front_zero v c x)
  have ht := back_ker v c hv hc _ hh
  have hm : back l m k x = 0 := by
    have hd : back l m k (dilate L x) = dilate v (back l m k x) :=
      congrArg Prod.fst (part_scale l m k v c x)
    rw [cancel,map_sub,map_smul,hd] at ht
    apply back_ker v (2*c) hv (by positivity) x
    rw [cancel,map_sub,map_smul,show back l m k (dilate _ x) = dilate v (back l m k x) from
      congrArg Prod.fst (part_scale l m k v (2*c) x)]
    exact ht
  exact (Word.partition l m k).injective (Prod.ext hm (hb x hx hm))

end Raw
end BMSZ.Analysis.Positive.ClassicalRoots
