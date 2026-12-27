import CombUnipotent.Analysis.IntegralCycleClear

/-! # An equivariant short exact sequence on every open orbit fibre -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}
variable {x y : Module.End ℂ V} {g : G}

omit [Module ℂ M] [IsScalarTower ℂ (Poly V) M] in
theorem Seq.fibre_pre (e : Seq (S := Poly V) u₀ u₁ u₂) [Module.Finite (Poly V) N]
    (d : Compatible s u₂) (hx : x ∈ C.p) (hcol : HasColumns x xs)
    (hi : output C xs ≤ Module.annihilator (Poly V) M) :
    (multiple M (point x).asIdeal).comap e.j = multiple L (point x).asIdeal := by
  apply le_antisymm _ (e.pre_le _)
  obtain ⟨P,a,c,ha,hc,h₁,h₂⟩ := lifts d e.q e.onto hx hcol hi
  intro z hz
  have h : (multiple L (point x).asIdeal).mkQ ((c*a) • z) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (e.clear h₁ h₂ hz)
  rw [map_smul,scalar_fibre L,map_mul,hc,ha,mul_one,one_smul] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h

def onFibre (d : Compatible s u₁) {ι : K → G}
    (h : ∀ k, (s.rep (ι k)⁻¹).conj x = x) (k : K) : Fibre M x →+ Fibre M x :=
  (d.fibre (h k)).toAddMonoidHom

def Seq.fibre (e : Seq (S := Poly V) u₀ u₁ u₂) [Module.Finite (Poly V) N]
    (d₀ : Compatible s u₀) (d : Compatible s u₁) (d₂ : Compatible s u₂)
    (hx : x ∈ C.p) (hcol : HasColumns x xs)
    (hi : output C xs ≤ Module.annihilator (Poly V) M)
    {ι : K → G} (h : ∀ k, (s.rep (ι k)⁻¹).conj x = x) :
    Seq (S := ℂ) (onFibre d₀ h) (onFibre d h) (onFibre d₂ h) := by
  let U := multiple L (point x).asIdeal
  let P := multiple M (point x).asIdeal
  let T := multiple N (point x).asIdeal
  have he : P.map e.q = T := e.image _
  have hj : P.comap e.j = U := e.fibre_pre d₂ hx hcol hi
  refine ⟨(U.mapQ P e.j hj.ge).restrictScalars ℂ,
    (P.mapQ T e.q (Submodule.map_le_iff_le_comap.mp he.le)).restrictScalars ℂ,
    ?_,?_,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro v
    obtain ⟨v,rfl⟩ := U.mkQ_surjective v
    intro hv
    exact (Submodule.Quotient.mk_eq_zero U).mpr (hj.le ((Submodule.Quotient.mk_eq_zero P).mp hv))
  · intro z
    obtain ⟨z,rfl⟩ := T.mkQ_surjective z
    obtain ⟨y,rfl⟩ := e.onto z
    exact ⟨P.mkQ y,rfl⟩
  · ext y
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨v,rfl⟩ := U.mkQ_surjective v
      change T.mkQ (e.q (e.j v)) = 0
      rw [e.qj,map_zero]
    obtain ⟨y,rfl⟩ := P.mkQ_surjective y
    intro hy
    have hq : e.q y ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (mem_ker.mp hy)
    rw [← he] at hq
    obtain ⟨z,hz,hy'⟩ := hq
    have hm : y-z ∈ e.j.range := by rw [e.exact,mem_ker,map_sub,hy',sub_self]
    obtain ⟨v,hv⟩ := hm
    refine ⟨U.mkQ v,?_⟩
    change P.mkQ (e.j v) = P.mkQ y
    rw [hv,map_sub,show P.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hz,sub_zero]
  · intro k v
    obtain ⟨v,rfl⟩ := U.mkQ_surjective v
    exact congrArg P.mkQ (e.left (ι k) v)
  intro k v
  obtain ⟨v,rfl⟩ := P.mkQ_surjective v
  exact congrArg T.mkQ (e.right (ι k) v)

end BMSZ.Analysis.SectionTen.Moment.Cycle
