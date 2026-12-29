import CombUnipotent.Orbit.Eigenflag.AwayComposition

/-! # First restricting the chart and then inverting the parameter -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {k R A B : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : B →+* A} {r s : R}

/-- Clearing by a power of the product suffices for surjectivity
after first localizing at r and then at the image of s. -/
theorem onto_away.localize_left (h : onto_away f (r*s)) :
    onto_away (Localization.awayMap f r) (algebraMap R (Localization.Away r) s) := by
  apply Localization.awayMap_surjective_iff.mpr
  intro y
  let u := algebraMap R (Localization.Away r)
  let v := algebraMap A (Localization.Away (f r))
  let p := Localization.awayMap f r
  have hp (a : R) : p (u a) = v (f a) := away_numerator f r a
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (f r) y
  obtain ⟨x,m,hx⟩ := Localization.awayMap_surjective_iff.mp h a
  have hu : IsUnit (u r) := IsLocalization.Away.algebraMap_isUnit r
  obtain ⟨t,ht⟩ := (hu.pow (n+m)).exists_left_inv
  refine ⟨u x * t,m,?_⟩
  change p (u x * t) = p (u s)^m * y
  have hv := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f r)) (f r))
  apply (hv.pow (n+m)).mul_right_cancel
  change p (u x * t) * (v (f r))^(n+m) = p (u s)^m * y * (v (f r))^(n+m)
  rw [← hp r,← map_pow,← map_mul,mul_assoc,ht,mul_one,hp,hx,map_mul,map_mul,map_pow,
    map_mul,hp,map_pow,hp,pow_add,mul_pow,← show y * (v (f r))^n = v a from ha]
  simp only [mul_assoc,mul_left_comm,mul_comm]

end BMSZ.Orbit.Eigenflag
