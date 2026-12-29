import CombUnipotent.AC.PowerProjection

/-! # The image quotient loses precisely the image of the power inclusion kernel -/

noncomputable section

namespace BMSZ.AC.Commutative
open Module Analysis.SectionTen.Moment
open scoped Classical TensorProduct

variable {R S G A M : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M]
  {a : G → A → A} {u : G → M →+ M} {I : Ideal R}
  (h : Preserves u I) (i : ℕ)

variable (S a)

/-- The given projection to the next image quotient, with no chosen splitting. -/
abbrev toImage :
    Theta R S a (h.action i) →ₗ[S] Image.Piece (diagonal R S a u).mkQ I i :=
  (ThetaQuotient.identity (R := R) (S := S) (a := a) (u := u)).project h i

theorem toImage_reduce (z : A ⊗[R] power M I i) :
    toImage S a h i (toLayer S a h i ((diagonal R S a (h.powers i).restrict).mkQ z)) =
      Image.toPiece (diagonal R S a u).mkQ I i z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact Image.graded_mk _ _ _ x y
  | add _ _ hx hy => simp only [map_add,hx,hy]

theorem toImage_zero (z : Theta R S a (h.powers i).restrict) :
    toImage S a h i (toLayer S a h i z) = 0 ↔
      fromPower S a h i z ∈ Image.part (diagonal R S a u).mkQ I (i+1) := by
  obtain ⟨z,rfl⟩ := (diagonal R S a (h.powers i).restrict).mkQ_surjective z
  rw [toImage_reduce]
  exact Submodule.Quotient.mk_eq_zero (Image.lower (diagonal R S a u).mkQ I i)

theorem toImage_ker :
    (toImage S a h i).ker = (fromPower S a h i).ker.map (toLayer S a h i) := by
  ext z
  rw [LinearMap.mem_ker,Submodule.mem_map]
  constructor
  · obtain ⟨x,rfl⟩ := toLayer_onto S a h i z
    intro hz
    obtain ⟨y,hy⟩ := (toImage_zero S a h i x).mp hz
    let b := (diagonal R S a (h.powers (i+1)).restrict).mkQ y
    have hb : fromPower S a h (i+1) b = fromPower S a h i x := hy
    refine ⟨x - nextPower S a h i b,?_,?_⟩
    · rw [LinearMap.mem_ker,map_sub,fromPower_next,hb,sub_self]
    rw [map_sub,((toLayer_exact S a h i) _).mpr ⟨b,rfl⟩,sub_zero]
  rintro ⟨x,hx,rfl⟩
  rw [toImage_zero,LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

theorem toImage_power (q : S)
    (hk : ∀ x, fromPower S a h i x = 0 → ∃ n : ℕ, q ^ n • x = 0)
    (z : Theta R S a (h.action i)) (hz : toImage S a h i z = 0) :
    ∃ n : ℕ, q ^ n • z = 0 := by
  rw [← LinearMap.mem_ker,toImage_ker] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨n,hn⟩ := hk x hx
  exact ⟨n,by rw [← map_smul,hn,map_zero]⟩

end BMSZ.AC.Commutative
