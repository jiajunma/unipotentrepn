import CombUnipotent.Annihilator.Bound

/-! # The stabilizer average of any lift of zero -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

section Average
variable {G H L V K : Type} [Group G] [Fintype G] [AddCommGroup L] [Group H] [Fintype H]
    [Group K] [Fintype K] [AddCommGroup V] [Module ℂ V] {A : Coset G L}
    {ρ : Representation ℂ G V} {P : Chart A ρ} {B : Weights A H}

theorem Shifts.mean_zero (T : Shifts P B)
    {q : L} (reg : Function.Injective fun u ↦ A.act u q)
    (μ : L) (x : V) (hx : P.value μ x = 0) (φ : K →* G)
    (hs : Stabilizes A μ φ) (hi : Function.Injective φ) :
    mean ρ φ x = 0 := by
  have e := T.sum_zero reg μ x hx
  have he : ∑ k, ρ (φ k) x =
      ∑ u ∈ Finset.univ.filter (fun u ↦ A.act u μ = A.act (1 : G) μ), ρ u x := by
    refine Finset.sum_bij (fun k _ ↦ φ k) ?_ (fun _ _ _ _ h ↦ hi h) ?_ (fun _ _ ↦ rfl)
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [A.one]; exact (hs _).mpr ⟨k,rfl⟩⟩
    intro u hu
    obtain ⟨k,hk⟩ := (hs u).mp ((Finset.mem_filter.mp hu).2.trans (A.one μ))
    exact ⟨k,Finset.mem_univ k,hk⟩
  rw [mean_apply,he,e,smul_zero]

end Average

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I : Type} {M : I → Fibre D.U}
    [A : BMSZ.LocalAssumptions.RootAndCentre R]
    [C : BMSZ.LocalAssumptions.FiniteCharacters T]

namespace Products
variable (P : Products T M) (c : Central R) (lam : B.Weight) (q : Q.Q)

include C in
theorem wall_mean [Fintype (Q.wall lam q)] (live : ∀ i, Nontrivial (M i).V)
    (x : Coh (P.system c.χ lam)) (hx : x.val q = 0) :
    mean (V := Coh (P.system c.χ lam)) (P.integralAction c lam) (Q.wall lam q).subtype x = 0 := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  let w := P.invariant c lam A.centre.2 T.invariantCharacters
  obtain ⟨p,hr,_⟩ := Q.regular lam R.root_geometry
  have e := (P.shifts c lam w R.root_geometry A.centre.2 C.orbits live).mean_zero
    (Q.free lam R.root_geometry (q := p) hr) q x hx (Q.wallIn lam q) (Q.stabilizes lam q R.root_geometry)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Q.stabilizer lam ↦ z.val) h)))
  rw [mean_apply] at e ⊢
  exact e

def evalAt := (chart (P.invariant c lam A.centre.2 T.invariantCharacters)).value q

omit C in
theorem wall_fixed (g : Q.wall lam q) :
    P.evalAt c lam q ∘ₗ P.integralAction c lam ((Q.wall lam q).subtype g) = P.evalAt c lam q := by
  apply LinearMap.ext
  intro x
  let w := P.invariant c lam A.centre.2 T.invariantCharacters
  let L := chart w
  change L.value q (RealTorus.Coherent.System.continuation w (Q.wallIn lam q g) x) = L.value q x
  rw [Chart.action,← map_inv,(Q.stabilizes lam q R.root_geometry _).mpr ⟨_,rfl⟩]

end Products
end BMSZ.Counting.Continuation.AV
