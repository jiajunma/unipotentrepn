import CombUnipotent.Orbit.ParabolicPrescribedPlane

/-! # JAMS A.4(c) on the two quotient sets -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {S S' : W →ₗ[ℂ] V} {F L : Submodule ℂ V} {l : ℕ}
namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  (hu : finrank ℂ U < finrank ℂ (ker N)) (R : Reduction C N)

include Z hs hn hu in
theorem planeMap_iff (S S' : Z.maximalEntries N s) :
    Z.SameLeading N S.val S'.val ↔
      (planeOrbits R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)).r
        (Z.planeMap R hs hn hu S) (Z.planeMap R hs hn hu S') :=
  Z.same_leading_small hs hn hu R S.prop S'.prop

/-- The relation comes from the stabilizer on the corner quotient. -/
def leadingOrbits (hs : RowType C s 0) (hn : RealElement C N)
    (hu : finrank ℂ U < finrank ℂ (ker N)) : Setoid (Z.maximalEntries N s) where
  r S S' := Z.SameLeading N S.val S'.val
  iseqv := by
    let R := reduction hn
    let t := planeOrbits R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)
    have h := Z.planeMap_iff hs hn hu R
    exact ⟨fun x ↦ (h x x).mpr (t.refl _),
      fun {x y} e ↦ (h y x).mpr (t.symm ((h x y).mp e)),
      fun {x y z} e f ↦ (h x z).mpr (t.trans ((h x y).mp e) ((h y z).mp f))⟩

include Z hs hn hu

/-- The induced bijection is determined by the actual map S ↦ V_S.
The nonemptiness conclusion below uses the lower bound on k. -/
theorem prop_A_4_c :
    ∃! e : Quotient (Z.leadingOrbits hs hn hu) ≃
        Quotient (planeOrbits R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)),
      ∀ S, e (Quotient.mk _ S) = Quotient.mk _ (Z.planeMap R hs hn hu S) := by
  have h := quotient_of_relation (Z.leadingOrbits hs hn hu)
    (planeOrbits R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U))
    (fun S A ↦ Z.planeMap R hs hn hu S = A)
    (fun S ↦ ⟨_,rfl⟩) (Z.planeMap_onto hs hn hu R)
    (by rintro x _ y _ rfl rfl; exact Z.planeMap_iff hs hn hu R x y)
  simpa using h

theorem small_nonempty (he : N^l = 0) (hk : 0 < finrank ℂ U)
    (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U) :
    ∃ S : Z.maximalEntries N s,
      Z.leadingPlane N S.val ∈ Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U) := by
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨X,hx,hr⟩ := Z.fibre_exists hs hn he hk hb
  have hm : Z.IsMaximal N s (project U V W X) := by
    change _ ∈ {S | Z.IsMaximal N s S}
    rw [← Z.leading_image hs hn he hk hb hL]
    exact ⟨X,(Z.regular_locus_iff hs hn hL).mpr ⟨hx,hr⟩,rfl⟩
  exact ⟨⟨_,hm⟩,Z.leading_plane hs hn hu R hm⟩

end WittData
end BMSZ.Orbit.Parabolic
