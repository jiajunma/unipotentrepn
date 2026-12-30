import CombUnipotent.Orbit.Eigenflag.SymmetricSpecialLength

/-! # The special length for each signed top matrix and each permitted term -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial
open ClassicalSpace.PolarOrbit SYD BMSZ.Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
  {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {s : Kind} {E : SYD} {D : ILS} {t : MvPolynomial τ ℂ}

/-- All signed top matrices, including both exclusions. The quotient
comes from the original linear Cartan equations and the original scalar. -/
theorem signed_geometric_length (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D)
    (hs : ∀ y, aeval (b y) t = y.2) :
    let z := image_class T (cols E) k b t
    let I := punctured_ideal (cartan_equations T (cols E) k b) z
    let r : ℕ := if exceptional (orthogonal s) k (cols E) then
      (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1
    (r = 0 → Subsingleton (image_completion T (cols E) k b ⧸ I)) ∧
      (r ≠ 0 → special_length (Ideal.Quotient.mk I z) r) := by
  obtain ⟨e,ha,π,_,hπ⟩ := completed_cartan (cols E) k b ht
  have h := symmetric_special_length hp.typed.partition hp.positive (permitted_second hp)
    hr.sign ht hc ha hπ hs
  dsimp only at h
  rw [fixed_prime_count hr hp ht hc hf ha hπ] at h
  exact h

/-- On a permitted output the generic length of the geometric scalar
fibre is exactly the factor multiplying the source coefficient. This
statement concerns the closure ring, before weighting by a module. -/
theorem term_geometric_length {c p : Signs} {m : SYD.Cycle}
    (hr : RowType C s 0) (hp : Permitted s k E) (ha : c ∈ choices s k E)
    (ht : T ∈ C.p) (hn : IsNilpotent T) (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c)) (hm : Over s (cols E) p m)
    (hs : ∀ y, aeval (b y) t = y.2) :
    let z := image_class T (cols E) k b t
    let I := punctured_ideal (cartan_equations T (cols E) k b) z
    special_length (Ideal.Quotient.mk I z) (SYD.multiplicity s k (rows E)) ∧
      inductionMap s k m (point D.unmark) =
        m (point E) * (SYD.multiplicity s k (rows E) : ℤ) := by
  have ht' := Infinitesimal.diagram_columns ht hn hf
  have hshape : HasShape (term s k E c) (induceComplex s k (cols E)) := by
    rw [← (hp.term_spec ha).2.2]
    exact fun _ ↦ rfl
  have hc := ht'.change (Augmentation.same_shape he hshape)
  have h := (signed_geometric_length hr hp ht hc hf hs).2
  rw [← marked_count hr hp ht hc hf, signed_term_count hr hp ha ht hn hf he] at h
  refine ⟨h (Nat.ne_of_gt (multiplicity_pos _ _ _)),?_⟩
  rw [he,hm.coefficient hp ha]

end BMSZ.Orbit.Eigenflag
