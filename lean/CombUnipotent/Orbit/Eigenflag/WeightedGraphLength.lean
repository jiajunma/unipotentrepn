import CombUnipotent.Orbit.Eigenflag.LatticeProductLength
import CombUnipotent.Orbit.Eigenflag.WeightedCoordinatesCard
import CombUnipotent.Orbit.Eigenflag.ConstantCoordinatesCard

/-! # Specialization length with independent multiplicities on the branches -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {R D M ι : Type} [CommRing R] [CommRing D] [IsDomain D]
  [AddCommGroup M] [Module R M] {p : Ideal R} [p.IsPrime] {s : R} {t : D}
  {n : ℕ} {v : R →+* (ι → D)} {q : D →+* R ⧸ p}

/-- Count an arbitrary finite set of coordinates over the given
branches. Several coordinates can map to one branch and some branches
can have no coordinates. -/
theorem coordinate_graph_length {κ : Type} [Finite κ] (l : κ → ι)
    (f : M →+ (κ → D)) (hi : Function.Injective f)
    (hf : ∀ a : R, ∀ x i, f (a • x) i = v a (l i) * f x i)
    (hb : ∀ y : κ → D, ∃ x, ∀ i, f x i = t ^ n * y i)
    (hs : ∀ i, v s i = t) (ht : t ≠ 0)
    (hc : ∀ a i, q (v a i) = Ideal.Quotient.mk p a) (hk : ∀ y, q y = 0 ↔ t ∣ y) :
    cokernel_length p.primeCompl (algebraMap R (Module.End R M) s) = Nat.card κ := by
  let j := (Finite.equivFin κ).symm
  let w := RingHom.pi fun i ↦ (Pi.evalRingHom _ (l (j i))).comp v
  let g : M →+ (Fin (Nat.card κ) → D) :=
    { toFun := fun x i ↦ f x (j i)
      map_zero' := by funext i; rw [map_zero]; rfl
      map_add' := by intro x y; funext i; rw [map_add]; rfl }
  have hw (a i) : w a i = v a (l (j i)) := rfl
  refine lattice_product_length (v := w) (n := n) g ?_ (fun a x i ↦ hf a x (j i))
    ?_ (fun i ↦ hs _) ht (fun a i ↦ hc a _) hk
  · intro x y h
    apply hi
    funext i
    obtain ⟨z,rfl⟩ := j.surjective i
    exact congrFun h z
  · intro y
    obtain ⟨x,hx⟩ := hb (fun i ↦ y (j.symm i))
    refine ⟨x,funext fun i ↦ ?_⟩
    change f x (j i) = _
    rw [Pi.mul_apply,Pi.pow_apply,hw,hs,hx,j.symm_apply_apply]

/-- The full localized length of the scalar quotient is the sum of
the branch ranks for a bounded inclusion in a product of free modules. -/
theorem weighted_graph_length [Fintype ι] (d : ι → ℕ)
    (f : M →+ ((Σ i, Fin (d i)) → D)) (hi : Function.Injective f)
    (hf : ∀ a : R, ∀ x i, f (a • x) i = v a i.1 * f x i)
    (hb : ∀ y : (Σ i, Fin (d i)) → D, ∃ x, ∀ i, f x i = t ^ n * y i)
    (hs : ∀ i, v s i = t) (ht : t ≠ 0)
    (hc : ∀ a i, q (v a i) = Ideal.Quotient.mk p a) (hk : ∀ y, q y = 0 ↔ t ∣ y) :
    cokernel_length p.primeCompl (algebraMap R (Module.End R M) s) = ∑ i, (d i : ℕ∞) := by
  rw [coordinate_graph_length Sigma.fst f hi hf hb hs ht hc hk,
    weighted_coordinates_card,Nat.cast_sum]

/-- The constant rank case includes both the empty product and rank zero. -/
theorem constant_graph_length [Finite ι] (d : ℕ)
    (f : M →+ ((ι × Fin d) → D)) (hi : Function.Injective f)
    (hf : ∀ a : R, ∀ x i, f (a • x) i = v a i.1 * f x i)
    (hb : ∀ y : (ι × Fin d) → D, ∃ x, ∀ i, f x i = t ^ n * y i)
    (hs : ∀ i, v s i = t) (ht : t ≠ 0)
    (hc : ∀ a i, q (v a i) = Ideal.Quotient.mk p a) (hk : ∀ y, q y = 0 ↔ t ∣ y) :
    cokernel_length p.primeCompl (algebraMap R (Module.End R M) s) =
      (d : ℕ∞) * Nat.card ι := by
  rw [coordinate_graph_length Prod.fst f hi hf hb hs ht hc hk,
    constant_coordinates_card,Nat.cast_mul,mul_comm]

end BMSZ.Orbit.Eigenflag
