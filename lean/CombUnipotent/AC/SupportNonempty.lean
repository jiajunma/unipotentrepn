import CombUnipotent.AC.DenseWitness

/-! # Nonempty closed support for every nonzero good filtration -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

omit [Group G] in
theorem Good.nontrivial [Nontrivial X] {k : G → Module.End ℂ X} (hF : Good F k) :
    Nontrivial F.Gr := by
  by_contra! h
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨n,hn⟩ := hF.exhaustive x
  induction n with
  | zero => rw [F.start,Submodule.mem_bot] at hn; exact hx hn
  | succ n ih =>
    have he : F.term (n+1) ⟨x,hn⟩ = 0 := h.elim _ _
    have hl : F.pureSection (n+1) ⟨x,hn⟩ ∈ F.lower :=
      (Submodule.Quotient.mk_eq_zero _).mp he
    apply ih
    have hz : (if n+1 = n+1 then x else 0) ∈ F.space n := hl n
    rwa [ite_eq_left rfl] at hz

variable [FiniteDimensional ℂ V]

/-- The Jacobson argument takes place on the actual finite type slice. -/
theorem Symbols.nonempty {N : Type} [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly V) N] [Nontrivial N] (hs : Mixed.OnSlice Q N) :
    (Symbols.support Q N).Nonempty := by
  by_contra h
  obtain ⟨m,t,u,_⟩ := Affine.descends hs
  have := Affine.finite_type Q
  let J := Module.annihilator (Affine.RingOf Q) N
  have ht : (⊤ : Ideal (Affine.RingOf Q)) ≤ J.radical := by
    apply Symbols.radical
    intro e he
    obtain ⟨x,rfl⟩ := (Affine.points Q).surjective e
    exfalso
    apply h
    refine ⟨x.val,x.prop,fun p hp ↦ ?_⟩
    rw [← Affine.annihilator (Q := Q)] at hp
    exact he _ hp
  obtain ⟨n,hn⟩ := ht (show (1 : Affine.RingOf Q) ∈ (⊤ : Ideal _) from trivial)
  rw [one_pow] at hn
  obtain ⟨a,ha⟩ := exists_ne (0 : N)
  exact ha ((one_smul (Affine.RingOf Q) a).symm.trans (Module.mem_annihilator.mp hn a))

theorem Symbols.nonempty_of_good [Nontrivial X] (hF : Good F M.K)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u)) :
    (Symbols.support Q F.Gr).Nonempty := by
  have := hF.nontrivial
  exact Symbols.nonempty (Symbols.on_slice ha)

end BMSZ.AC
