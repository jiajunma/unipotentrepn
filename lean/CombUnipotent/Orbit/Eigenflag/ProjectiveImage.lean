import CombUnipotent.Orbit.Eigenflag.FiniteConeChart

/-! # Closedness of the projective image by separating empty fibres -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}

/-- The base points admitting a projective point, excluding the
vertex even if the vertex belongs to the cone over every base point. -/
def projective_image (S : Set ((R →ₐ[k] k) × (σ → k))) : Set (R →ₐ[k] k) :=
  {x | ∃ z, (x,z) ∈ S ∧ z ≠ 0}

theorem projective_separator [IsAlgClosed k] [Algebra.FiniteType k R] [Finite σ]
    (hc : cone_closed S) (hs : ∀ y z, (y,z) ∈ S → ∀ c : k, (y,c • z) ∈ S)
    (hx : x ∉ projective_image S) :
    ∃ r : R, x r = 1 ∧ ∀ y ∈ projective_image S, y r = 0 := by
  have hh : (0 : MvPolynomial σ R).IsHomogeneous 1 :=
    (homogeneousSubmodule σ R 1).zero_mem
  have hv := hc.vertex (x := x) (h := 0)
    (fun z hz hn ↦ (hx ⟨z,hz,hn⟩).elim)
  obtain ⟨r,hr,n,hd⟩ := hv.reduce (cone_homogeneous hs) hh
  obtain ⟨he,ho⟩ := cone_open (S := S) (h := 0) hr (fun p ↦ hd.no_infinity p)
  refine ⟨r,he,?_⟩
  rintro y ⟨z,hz,hn⟩
  exact by_contra fun hy ↦ ho _ _ hz hy hn (map_zero _)

/-- The image under the projection of the associated projective
incidence is cut out by an ideal in the base ring. -/
theorem projective_image_closed [IsAlgClosed k] [Algebra.FiniteType k R] [Finite σ]
    (hc : cone_closed S) (hs : ∀ y z, (y,z) ∈ S → ∀ c : k, (y,c • z) ∈ S) :
    ∃ J : Ideal R, projective_image S = {x | J ≤ RingHom.ker x.toRingHom} := by
  let J := ⨅ y : projective_image S, RingHom.ker y.val.toRingHom
  refine ⟨J,Set.ext fun x ↦ ⟨fun hx ↦ iInf_le
    (fun y : projective_image S ↦ RingHom.ker y.val.toRingHom) ⟨x,hx⟩,?_⟩⟩
  intro hx
  by_contra he
  obtain ⟨r,hr,hy⟩ := projective_separator hc hs he
  have ht : r ∈ J := Ideal.mem_iInf.mpr (fun y ↦ hy _ y.prop)
  have hz : x r = 0 := hx ht
  exact one_ne_zero (hr.symm.trans hz)

end BMSZ.Orbit.Eigenflag
