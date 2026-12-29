import CombUnipotent.Orbit.Eigenflag.ConeComponents

/-! # Lifting high-degree forms from the fibre at infinity -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial
open scoped Pointwise

variable {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {m : Ideal R}
  {h : MvPolynomial σ R} {n : ℕ}

/-- The fibre at infinity has only the cone vertex. -/
def vertex_fibre (I : Ideal (MvPolynomial σ R)) (m : Ideal R) (h : MvPolynomial σ R) : Prop :=
  idealOfVars σ R ≤ (I ⊔ Ideal.span {h} ⊔ m.map C).radical

theorem vertex_fibre.high_degree [Finite σ] (hv : vertex_fibre I m h) :
    ∃ n : ℕ, ∀ p : MvPolynomial σ R, p.IsHomogeneous (n+1) →
      p ∈ I ⊔ Ideal.span {h} ⊔ m.map C := by
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hv
    (Submodule.fg_span (Set.finite_range X))
  refine ⟨n,fun p hp ↦ hn ((mem_pow_idealOfVars_iff _ _).mpr ?_)⟩
  intro d hd
  rw [Finsupp.degree_eq_weight_one]
  exact (Nat.le_succ n).trans_eq (hp (mem_support_iff.mp hd)).symm

/-- Keep the grading when lifting the fibre equations to the base. -/
theorem vertex_fibre.components [Finite σ] (hv : vertex_fibre I m h)
    (hi : cone_ideal I) (hh : h.IsHomogeneous 1) :
    ∃ n : ℕ, homogeneousSubmodule σ R (n+1) ≤
      (I.restrictScalars R ⊔ (homogeneousSubmodule σ R n).map (LinearMap.mulLeft R h)) ⊔
        m • homogeneousSubmodule σ R (n+1) := by
  obtain ⟨n,hn⟩ := hv.high_degree
  refine ⟨n,?_⟩
  intro p hp
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (hn p hp)
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hd
  apply_fun homogeneousComponent (n+1) at e
  rw [map_add,map_add,linear_component hh,homogeneousComponent_eq_self hp] at e
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,hi _ hc _,
    _,⟨_,homogeneousComponent_mem n v,rfl⟩,rfl⟩,_,base_component hb _,e⟩

end BMSZ.Orbit.Eigenflag
