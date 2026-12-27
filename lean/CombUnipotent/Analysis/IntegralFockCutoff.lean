import CombUnipotent.Analysis.IntegralFockType

/-! # Bounding the filtration degree of all copies of a given type -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V K Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [Group K] {S : Submodule ℂ (K → ℂ)} {F : Layers V Y} {a : K → Module.End ℂ Y}

def probe (F : Layers V Y) (n : ℕ) : F.Gr →ₗ[ℂ] (Y ⧸ F.space n) :=
  F.lower.liftQ ((F.space n).mkQ.comp ((LinearMap.proj (n+1)).comp F.sections.subtype))
    (fun _ h ↦ (Submodule.Quotient.mk_eq_zero _).mpr (h n))

theorem probe_term (F : Layers V Y) (n : ℕ) (x : F.space (n+1)) :
    probe F n (F.term (n+1) x) = (F.space n).mkQ x.val := by
  change (F.space n).mkQ (if n+1 = n+1 then x.val else 0) = _
  rw [ite_eq_left rfl]

private theorem high_vanish {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (p : X →ₗ[ℂ] F.Gr) :
    ∃ N, ∀ n ≥ N, ∀ x, probe F n (p x) = 0 := by
  let b := finBasis ℂ X
  choose u hu using fun i ↦ F.lower.mkQ_surjective (p (b i))
  choose N hN using fun i ↦ (u i).prop.2
  refine ⟨Finset.univ.sup N,fun n hn x ↦ ?_⟩
  have he : (probe F n).comp p = 0 := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,← hu]
    change (F.space n).mkQ ((u i).val (n+1)) = 0
    have hh := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn
    rw [hN _ _ (by omega),map_zero]
  exact DFunLike.congr_fun he x

variable (hs : ∀ k n x, x ∈ F.space n → a k x ∈ F.space n)

def moved (hs : ∀ k n x, x ∈ F.space n → a k x ∈ F.space n)
    (k : K) : Module.End ℂ F.Gr where
  toFun := Fock.move (a k) (hs k)
  map_add' := map_add _
  map_smul' c x := by
    simp [Fock.move]

omit [Group K] in
theorem moved_term (k : K) (n) (x : F.space n) :
    moved hs k (F.term n x) = F.term n ⟨a k x.val,hs k n _ x.prop⟩ :=
  Fock.move_term _ _ _ _

theorem top_term {n : ℕ} (f : copies S a) (h : ∀ b, f.val b ∈ F.space n) :
    (F.term n).comp (f.val.codRestrict _ h) ∈ copies S (moved hs) := by
  intro k u v e
  rw [LinearMap.comp_apply,LinearMap.comp_apply,moved_term]
  exact congrArg _ (Subtype.ext (f.prop k u v e))

variable [FiniteDimensional ℂ S]

theorem cutoff [FiniteDimensional ℂ (copies S (moved hs))] :
    ∃ N, ∀ f : copies S a, (∃ n, ∀ b, f.val b ∈ F.space n) → ∀ b, f.val b ∈ F.space N := by
  let e := finBasis ℂ S
  let W := copies S (moved hs)
  choose N hN using fun i ↦ high_vanish ((LinearMap.applyₗ (e i)).comp W.subtype)
  let m := Finset.univ.sup N
  refine ⟨m,?_⟩
  rintro f ⟨n,hn⟩
  induction n with
  | zero => exact fun b ↦ F.mono (Nat.zero_le m) (hn b)
  | succ n ih =>
    by_cases he : n < m
    · exact fun b ↦ F.mono he (hn b)
    apply ih
    intro b
    let T : W := ⟨_,top_term hs f hn⟩
    have h : (probe F n).comp T.val = 0 := by
      apply e.ext
      exact fun i ↦ hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans
        (le_of_not_gt he)) T
    have hh : probe F n (F.term (n+1) ⟨f.val b,hn b⟩) = 0 := DFunLike.congr_fun h b
    rw [probe_term] at hh
    exact (Submodule.Quotient.mk_eq_zero _).mp hh

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
