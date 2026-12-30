import CombUnipotent.Orbit.Eigenflag.SymmetricBranches
import CombUnipotent.Orbit.Eigenflag.PuncturedClosure

/-! # Length of the scalar fibre of the actual punctured Cartan closure -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
  {π : Equiv.Perm (minimalPrimes (image_completion T xs k b))}

/-- Compute the actual special length after taking the closure from
the punctured locus. With no stable prime this closure is empty. -/
theorem symmetric_special_length
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs))
    (ha : cartan_action T xs k b e)
    (hπ : ∀ p, (π p).val = p.val.comap e.toRingEquiv.toRingHom)
    {s : MvPolynomial τ ℂ} (hs : ∀ y, aeval (b y) s = y.2) :
    let z := image_class T xs k b s
    let I := punctured_ideal (cartan_equations T xs k b) z
    let r := {p | π p = p}.ncard
    (r = 0 → Subsingleton (image_completion T xs k b ⧸ I)) ∧
      (r ≠ 0 → special_length (Ideal.Quotient.mk I z) r) := by
  obtain ⟨n,m,q,u,W,v,L,N,_,h₀,hv,_,hb,hj,hr,hd,⟨g,hg,_,_,_⟩,_⟩ :=
    symmetric_graphs hp hk h₂ he ht hc ha hπ hs
  have := (central_planes_nonempty_finite hp hk h₂ he ht.1 hc).2
  have := Finite.of_equiv _ L.symm
  have hz := (positive_branch_coordinates hv (congrArg (image_class T xs k b) h₀) L π).1
  obtain ⟨hempty,hpos⟩ := punctured_graph_length (g := g) hb hz hj hr hd hg
  have hcard := Nat.card_coe_set_eq {p | π p = p}
  refine ⟨fun h ↦ hempty ?_,fun h ↦ ?_⟩
  · exact ⟨fun p ↦ (Nat.ne_of_gt (Nat.card_pos_iff.mpr
      ⟨⟨p⟩,inferInstance⟩)) (hcard.trans h)⟩
  · exact hcard ▸ hpos (Set.nonempty_of_ncard_ne_zero h).to_subtype

end BMSZ.Orbit.Eigenflag
