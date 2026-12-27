import CombUnipotent.Analysis.IntegralCycleReflectionDatum
import CombUnipotent.Analysis.IntegralLeviSourceSum

/-!
# The full class of an admissible fibre of arbitrary dimension

Use the same basis as the marked calculation. Removing one coordinate
gives an exact sequence of regular actions in the full Grothendieck group.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS OrbitFibre.Regular
open scoped Classical Fibres

universe u
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {i : O.points} {n : ℕ}

def diagonal (e : Fin n → Datum s (O.matrix i)) :
    groupAt s O i →* Module.End ℂ (Fin n → ℂ) where
  toFun g :=
    { toFun := fun x j ↦ (e j).action g.val * x j
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _ }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext j
    change (e j).action 1 * x j = x j
    rw [(e j).action_one,one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext j
    change (e j).action (g.val*h.val) * x j = (e j).action g.val * ((e j).action h.val * x j)
    rw [(e j).action_mul (central_at g) (central_at h),mul_assoc]

def drop (n : ℕ) : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun j ↦ LinearMap.proj j.succ

theorem diagonal_tail (e : Fin (n+1) → Datum s (O.matrix i))
    (h : Polynomial (groupAt s O) (coordinates s) (diagonal e)) :
    Polynomial (groupAt s O) (coordinates s) (diagonal (fun j : Fin n ↦ e j.succ)) := by
  intro x
  obtain ⟨f,hf,he⟩ := h (Fin.cons 0 x)
  refine ⟨_,hf.post (drop n),fun g ↦ ?_⟩
  rw [he]
  funext j
  change (e j.succ).action g.val * Fin.cons (α := fun _ ↦ ℂ) 0 x j.succ =
    (e j.succ).action g.val * x j
  rw [Fin.cons_succ]

theorem diagonal_seq (e : Fin (n+1) → Datum s (O.matrix i)) :
    Nonempty (Seq (S := ℂ) (operators (lineAction (e 0))) (operators (diagonal e))
      (operators (diagonal (fun j : Fin n ↦ e j.succ)))) := by
  let j : ℂ →ₗ[ℂ] (Fin (n+1) → ℂ) := LinearMap.single ℂ (fun _ ↦ ℂ) 0
  have h₀ (x) : j x 0 = x := by simp [j]
  have h₁ (x) (k : Fin n) : j x k.succ = 0 := by simp [j]
  refine ⟨j,drop n,?_,?_,?_,?_,fun _ _ ↦ rfl⟩
  · intro x y h
    exact (h₀ x).symm.trans ((congrFun h 0).trans (h₀ y))
  · intro x
    exact ⟨Fin.cons 0 x,funext fun k ↦ Fin.cons_succ (α := fun _ ↦ ℂ) 0 x k⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_ker.mpr (funext (h₁ z))
    intro hx
    refine ⟨x 0,?_⟩
    funext k
    cases k using Fin.cases with
    | zero => exact h₀ _
    | succ k => exact (h₁ _ _).trans (congrFun (mem_ker.mp hx) k).symm
  intro g x
  funext k
  change j ((e 0).action g.val * x) k = (e k).action g.val * j x k
  cases k using Fin.cases with
  | zero => rw [h₀,h₀]
  | succ k => rw [h₁,h₁,mul_zero]

theorem diagonal_atoms (e : Fin n → Datum s (O.matrix i))
    (h : Polynomial (groupAt s O) (coordinates s) (diagonal e)) :
    ofAction h = ∑ j, atom (e j) := by
  induction n with
  | zero => rw [ofAction_zero h,Finset.univ_eq_empty,Finset.sum_empty]
  | succ n ih =>
    rw [Fin.sum_univ_succ,ofAction_add (line_regular (e 0)) h (diagonal_tail e h)
      (diagonal_seq e).some,ih _ (diagonal_tail e h)]
    rfl

theorem equiv_small {α H ι : Type} {X Y : Type*} [Group H] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    {U : α → Subgroup H} {r : H → ι → ℂ} {j : α}
    {p : U j →* Module.End ℂ X} {q : U j →* Module.End ℂ Y}
    (ha : Polynomial U r p) (hb : Polynomial U r q)
    (f : X ≃ₗ[ℂ] Y) (hf : ∀ g x, f (p g x) = q g (f x)) :
    ofAction ha = ofAction hb := by
  let c : U j →* Module.End ℂ (Fin 0 → ℂ) := 1
  have hc : Polynomial U r c := fun x ↦ ⟨_,Expression.constant x,fun _ ↦ rfl⟩
  let m := ((coords X).symm.trans f).trans (coords Y)
  have : Subsingleton (entry hc).space := (coords (Fin 0 → ℂ)).surjective.subsingleton
  have h : Exact (entry ha) (entry hb) (entry hc) := by
    refine ⟨rfl,rfl,⟨m.toLinearMap,0,m.injective,fun z ↦ ⟨0,Subsingleton.elim _ _⟩,
      ?_,?_,fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · rw [LinearMap.ker_zero]
      exact range_eq_top.mpr m.surjective
    intro g x
    change coords Y (f ((coords X).symm (coords X (p g ((coords X).symm x))))) =
      coords Y (q g ((coords Y).symm (coords Y (f ((coords X).symm x)))))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact congrArg (coords Y) (hf g _)
  have he : ofAction hb = ofAction ha + ofAction hc :=
    (bundles U r).bundle_add (i := entry ha) (j := entry hb) (k := entry hc) h
  rwa [ofAction_zero hc,add_zero,eq_comm] at he

theorem basis_atoms {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {p : groupAt s O i →* Module.End ℂ X}
    (h : Polynomial (groupAt s O) (coordinates s) p)
    (B : Module.Basis (Fin n) ℂ X) (e : Fin n → Datum s (O.matrix i))
    (he : ∀ j g, p g (B j) = (e j).action g.val • B j) :
    ofAction h = ∑ j, atom (e j) := by
  have hb (g) (x : X) : B.equivFun (p g x) = diagonal e g (B.equivFun x) := by
    have hl : B.equivFun.toLinearMap ∘ₗ p g = diagonal e g ∘ₗ B.equivFun.toLinearMap := by
      apply B.ext
      intro j
      funext k
      change B.equivFun (p g (B j)) k = (e k).action g.val * B.equivFun (B j) k
      rw [he,map_smul,Pi.smul_apply,smul_eq_mul,B.equivFun_self]
      by_cases hk : j = k
      · subst k; rfl
      rw [ite_eq_right hk,mul_zero,mul_zero]
    exact LinearMap.congr_fun hl x
  have hd : Polynomial (groupAt s O) (coordinates s) (diagonal e) := by
    intro x
    obtain ⟨f,hf,hf'⟩ := h (B.equivFun.symm x)
    refine ⟨_,hf.post B.equivFun.toLinearMap,fun g ↦ ?_⟩
    rw [hf',LinearEquiv.coe_toLinearMap,hb,LinearEquiv.apply_symm_apply]
  exact (equiv_small h hd B.equivFun hb).trans (diagonal_atoms e hd)

variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {k : Kind} {η : G →* ℂ}

theorem split_term [Module.Finite (Poly V) M] (ha : d.Algebraic)
    (L : Splitting d (O.matrix i) k η) : term d i = ∑ j, atom (L.e j) := by
  have := finite_fibre M (O.matrix i)
  rw [term_eq ha i]
  exact basis_atoms (regular ha i) L.B L.e (fun j g ↦ L.scalar j _ (fixed i g))

theorem split_both [Module.Finite (Poly V) M] (J : Indexed s O)
    (ha : d.Algebraic) (hr : Graded.Realizes C k) (i : O.points)
    (L : Splitting d (O.matrix i) k η) :
    (term d i,J.term η d i) = ∑ j, (atom (L.e j),MYD.generator (L.mark j)) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact split_term ha L
  rw [Prod.snd_sum]
  exact L.source_term J i hr

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
