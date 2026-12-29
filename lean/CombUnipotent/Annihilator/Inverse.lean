import CombUnipotent.Annihilator.SimpleFamily
import CombUnipotent.Annihilator.Integral

/-! # Inversion over the integers inside a single root-lattice block -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

section Inversion
variable {I J V : Type} [AddCommGroup V] [Module ℂ V]

/-- Invert a unitriangular family inside any set of rows closed under
composition factors. Use the additive group, so integer coefficients suffice. -/
theorem triangular_int [Finite J] (U : Submodule ℤ (KGroup I)) (s : Set J) (j : J → I)
    (r : J → ℕ) (a : J → List I) (ha : ∀ k ∈ s, classOf (a k) ∈ U)
    (h : ∀ k ∈ s, ∃ l : List I, (a k).Perm (j k :: l) ∧
      ∀ i ∈ l, ∃ u ∈ s, r k < r u ∧ j u = i) :
    ∀ k ∈ s, irrBasis I (j k) ∈ U := by
  obtain ⟨m,hm⟩ := (Set.finite_range r).bddAbove
  have step (n : ℕ) (k : J) (hk : k ∈ s) (hn : m < n + r k) :
      irrBasis I (j k) ∈ U := by
    induction n generalizing k with
    | zero =>
      have := hm (Set.mem_range_self k)
      omega
    | succ n ih =>
      obtain ⟨l,hl,hh⟩ := h k hk
      have ht : classOf l ∈ U := by
        unfold classOf
        apply list_sum_mem
        intro y hy
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
        obtain ⟨u,hu,hr,rfl⟩ := hh i hi
        apply ih u hu
        omega
      have e := ha k hk
      rw [classOf,(hl.map _).sum_eq,List.map_cons,List.sum_cons] at e
      exact (U.add_mem_iff_left ht).mp e
  exact fun k hk ↦ step (m+1) k hk (by omega)

/-- The coefficient of a vector in an integer span is integral and
vanishes outside the indexing set. -/
theorem integer_coordinates (b : Basis J ℂ V) {s : Set J} {x : V}
    (hx : x ∈ Submodule.span ℤ (b '' s)) (v : J) :
    ∃ n : ℤ, b.coord v x = n ∧ (v ∉ s → n = 0) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,hu,rfl⟩ := hy
    rw [Basis.coord_apply,Basis.repr_self_apply]
    by_cases e : u = v
    · subst u
      exact ⟨1,by simp,fun hn ↦ (hn hu).elim⟩
    exact ⟨0,by simp [e],fun _ ↦ rfl⟩
  | zero => exact ⟨0,by simp,fun _ ↦ rfl⟩
  | add x y _ _ h k =>
    obtain ⟨i,hi,ei⟩ := h
    obtain ⟨j,hj,ej⟩ := k
    exact ⟨i+j,by rw [map_add,hi,hj,Int.cast_add],fun h ↦ by rw [ei h,ej h,add_zero]⟩
  | smul a y _ h =>
    obtain ⟨i,hi,ei⟩ := h
    exact ⟨a*i,by rw [map_zsmul,hi,Int.cast_mul,zsmul_eq_mul],
      fun h ↦ by rw [ei h,mul_zero]⟩

end Inversion

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

omit H in
include N in
theorem direct_support (q : Q.Q) (u v : R.weyl) (e : Z.mult (lam+q.val) u v ≠ 0) :
    u⁻¹ * v ∈ R.integralGroup lam :=
  Q.transfer R.root_geometry lam q u v (N.linkage _ _
    (List.count_pos_iff.mp (Nat.pos_of_ne_zero e)))

include N in
/-- Integer inversion with support on the right coset. -/
theorem inverse_span (u : R.weyl) (s : Set R.weyl)
    (hs : ∀ v, u⁻¹ * v ∈ R.integralGroup lam → v ∈ s) :
    Z.irreducible P c lam u ∈ Submodule.span ℤ ((Z.basis P c lam).b '' s) := by
  have := R.root_geometry.finite
  let p := (Q.regular lam R.root_geometry).choose
  have hr := (Q.regular lam R.root_geometry).choose_spec.1
  let ev : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I :=
    (chart (P.invariant c lam A.centre.2 T.invariantCharacters)).value p
  have hi : Function.Injective ev := Chart.injective _
    (P.injective c lam R.root_geometry A.centre.2 T.invariantCharacters C.orbits
      (fun i ↦ (Y.simple i).1) p hr)
  let S := Submodule.span ℤ ((Z.basis P c lam).b '' s)
  let U := S.map (ev.restrictScalars ℤ)
  let A₀ := {w : R.weyl | u⁻¹*w ∈ R.integralGroup lam}
  obtain ⟨r,t⟩ := H.triangular _ hr
  have hw (w : R.weyl) (h : w ∈ A₀) : Z.verma (w.val (lam+p.val)) ∈ U :=
    ⟨_,Submodule.subset_span ⟨w,hs w h,rfl⟩,(Z.basis P c lam).value w p⟩
  have hx : Z.simple (u.val (lam+p.val)) ∈ U := by
    apply triangular_int U A₀ (fun w ↦ Z.label (w.val (lam+p.val))) r
      (fun w ↦ Z.factors (w.val (lam+p.val))) hw _ u (by simp [A₀])
    intro w h
    obtain ⟨l,hl,hh⟩ := t w
    refine ⟨l,hl,fun i hi ↦ ?_⟩
    obtain ⟨v,hv,rfl⟩ := hh i hi
    have hm : w⁻¹ * v ∈ R.integralGroup lam :=
      Q.transfer R.root_geometry lam p w v (N.linkage _ _
        (hl.mem_iff.mpr (List.mem_cons_of_mem _ hi)))
    exact ⟨v,by simpa [A₀,mul_assoc] using (R.integralGroup lam).mul_mem h hm,hv,rfl⟩
  obtain ⟨x,hx,he⟩ := hx
  have eq : x = Z.irreducible P c lam u :=
    hi (show ev x = _ from he.trans ((Z.atRegular P c lam p hr).prop u).symm)
  exact eq ▸ hx

include N in
theorem integer (u v : R.weyl) :
    ∃ n : ℤ, (Z.basis P c lam).b.coord v (Z.irreducible P c lam u) = (n : ℂ) := by
  have h := Z.inverse_span P c lam u Set.univ (fun _ _ ↦ trivial)
  obtain ⟨n,hn,_⟩ := integer_coordinates (J := R.weyl) (V := Coh (P.system c.χ lam))
    (Z.basis P c lam).b (s := Set.univ) (x := Z.irreducible P c lam u) h v
  exact ⟨n,hn⟩

/-- The integer Jantzen matrix, with the row indexed by a simple family. -/
def jantzen (u v : R.weyl) : ℤ := (Z.integer P c lam u v).choose

theorem jantzen_cast (u v : R.weyl) :
    (Z.jantzen P c lam u v : ℂ) =
      (Z.basis P c lam).b.coord v (Z.irreducible P c lam u) :=
  (Z.integer P c lam u v).choose_spec.symm

theorem expansion [Fintype R.weyl] (u : R.weyl) :
    Z.irreducible P c lam u =
      ∑ v, (Z.jantzen P c lam u v : ℂ) • (Z.basis P c lam).b v := by
  simp_rw [Z.jantzen_cast,Basis.coord_apply]
  exact ((Z.basis P c lam).b.sum_repr _).symm

/-- Right cosets are distinct precisely when u⁻¹v is outside W(Λ). -/
theorem lemma_3_5 (u v : R.weyl) (h : u⁻¹ * v ∉ R.integralGroup lam) :
    Z.jantzen P c lam u v = 0 := by
  let s := {w : R.weyl | u⁻¹*w ∈ R.integralGroup lam}
  have hx := Z.inverse_span P c lam u s (fun _ h ↦ h)
  obtain ⟨n,hn,hz⟩ := integer_coordinates (J := R.weyl) (V := Coh (P.system c.χ lam))
    (Z.basis P c lam).b (s := s) (x := Z.irreducible P c lam u) hx v
  have e := (Z.jantzen_cast P c lam u v).trans hn
  rw [hz h] at e
  exact_mod_cast e


end Standards
end BMSZ.Counting.Continuation.AV
