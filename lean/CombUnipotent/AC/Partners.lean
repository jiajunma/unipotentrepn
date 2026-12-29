import CombUnipotent.AC.Kernel

/-! # The joint stabilizer and its two projections -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

variable {f f' : W →ₗ[ℂ] V} {g g' : G} {k k' : H}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem matches_one (s : Cover G Q) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    s.Matches t f 1 1 := by
  intro v
  rw [map_one,map_one]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem matches_mul (h : s.Matches t f g k) (h' : s.Matches t f g' k') :
    s.Matches t f (g*g') (k*k') := by
  intro v
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,h',h]

def joint (s : Cover G Q) (t : Cover H P) (f : W →ₗ[ℂ] V) : Subgroup (G × H) where
  carrier := {a | s.Matches t f a.1 a.2}
  one_mem' := matches_one s t f
  mul_mem' := fun h h' ↦ matches_mul h h'
  inv_mem' := fun h ↦ Cover.Matches.inverse h

variable {i : (orbitRanks Q ys).points} {j : (orbitRanks P xs).points}

theorem source_mem (hf : f ∈ incident P Q i j) (h : s.Matches t f g k) : g ∈ At s i := by
  apply mem_at
  rw [← hf.2.2]
  exact h.centralizes

theorem target_mem (hf : f ∈ incident P Q i j) (h : s.Matches t f g k) : k ∈ At t j := by
  apply mem_at
  rw [← hf.2.1]
  exact h.target

def snd (s : Cover G Q) (t : Cover H P) (hf : f ∈ incident P Q i j) :
    joint s t f →* At t j where
  toFun u := ⟨u.val.2,target_mem hf (show s.Matches t f u.val.1 u.val.2 from u.prop)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- No regular choice of partners is required. -/
def Partners (s : Cover G Q) (t : Cover H P) (i : (orbitRanks Q ys).points)
    (j : (orbitRanks P xs).points) (f : W →ₗ[ℂ] V) : Prop :=
  ∀ k : At t j, ∃ g : At s i, s.Matches t f g.val k.val

theorem onto (hf : f ∈ incident P Q i j) (hp : Partners s t i j f) :
    Function.Surjective (snd s t hf) := by
  intro k
  obtain ⟨g,hg⟩ := hp k
  exact ⟨⟨(g.val,k.val),hg⟩,rfl⟩

section Chart
open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}

theorem partners (s : Cover G Q) (t : Cover H P) (c : Polarized P Q xs α β)
    (hf : f ∈ incident P Q i j) : Partners s t i j f := by
  intro k
  obtain ⟨z,hz,rfl⟩ := in_chart c hf
  obtain ⟨g,hg⟩ := c.partner_exists s ((orbitRanks P xs).column j j.prop) hz (fixes k)
  exact ⟨⟨g,source_mem hf hg⟩,hg⟩

theorem transitive (s : Cover G Q) (c : Polarized P Q xs α β)
    (hf : f ∈ incident P Q i j) (hf' : f' ∈ incident P Q i j) :
    ∃ g : At s i, ∀ v, s.rep g.val (f v) = f' v := by
  obtain ⟨z,hz,rfl⟩ := in_chart c hf
  obtain ⟨w,hw,rfl⟩ := in_chart c hf'
  obtain ⟨g,hg⟩ := c.one_orbit s ((orbitRanks P xs).column j j.prop) hz hw
  have h : g ∈ At s i := by
    apply mem_at
    rw [← hf.2.2,← P.momentRight_howeAction Q (P.complexK.one_mem).1 (s.compact g).1,
      hg,hf.2.2,hf'.2.2]
  refine ⟨⟨g,h⟩,fun v ↦ ?_⟩
  exact LinearMap.congr_fun hg v

end Chart
end BMSZ.AC.Joint
