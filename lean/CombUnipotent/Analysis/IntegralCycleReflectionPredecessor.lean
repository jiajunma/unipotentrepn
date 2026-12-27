import CombUnipotent.Analysis.IntegralCycleReflectionRecover

/-!
# Carrying the full induction hypothesis through the two lifts

For the first input there is equality with the geometric class for
the smaller painted diagram. On an intermediate input only an upper
bound is needed. Both comparisons give the requisite fibre data.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open scoped Classical Fibres

universe u
variable {G V : Type} {K : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {k : Kind} {η : G →* ℂ}

theorem paired_component {p : (full s O).K × MarkedCycle} (hp : p ∈ paired s O k η)
    (x : MarkedPoint) : 0 ≤ p.2 x ∧ p.2 x ≤ forget p.2 (forgetPoint x) := by
  induction hp using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i,e,E,_,_,_,rfl⟩ := hz
    change 0 ≤ generator E x ∧ generator E x ≤ forget (generator E) (forgetPoint x)
    rw [forget_generator,SYD.basis,← forgetPoint_eq E]
    by_cases h : x = E.marked
    · subst x
      simp [generator,forgetPoint_eq]
    rw [generator,Finsupp.single_eq_of_ne h]
    exact ⟨le_rfl,Finsupp.single_nonneg.mpr zero_le_one _⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Prod.snd_add,add_apply,map_add]
    exact ⟨add_nonneg hx.1 hy.1,add_le_add hx.2 hy.2⟩

variable [FiniteDimensional ℂ V] (J : Indexed s O) (hr : Graded.Realizes C k)
  (hc : Correction s η)

include J hr hc in
theorem paired_small_le {p q : (full s O).K × MarkedCycle}
    (hp : p ∈ paired s O k η) (hq : q ∈ paired s O k η)
    (h : p.1 ≤ q.1) (hw : ∀ i : O.points, (full s O).weak q.1 i ≤ 1) : p.2 ≤ q.2 := by
  intro x
  by_cases hx : x ∈ Set.range (encode J hr hc)
  · obtain ⟨e,rfl⟩ := hx
    rcases lt_or_ge 0 (p.2 (encode J hr hc e)) with hpos|hzero
    · have ha := (paired_component hp (encode J hr hc e)).2
      rw [← paired_weak J hp,encode_orbit,weak_self] at ha
      have he : (full s O).weak p.1 e.1 = (full s O).weak q.1 e.1 := by
        have hb := Fibres.Below.weak_le h e.1
        have hu := hw e.1
        omega
      have ht : traceAt p.1 e.1 = traceAt q.1 e.1 := funext fun g ↦ character_of_le g h he
      have hf : coefficients e.1 p.1 = coefficients e.1 q.1 :=
        congrArg (characters s O e.1).leftInverse ht
      apply le_of_eq
      apply Int.cast_injective (α := ℂ)
      rw [← paired_at J hr hc hp,← paired_at J hr hc hq,hf]
    exact hzero.trans (paired_component hq _).1
  rw [paired_support J hr hc hp hx,paired_support J hr hc hq hx]

variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {ρ : K → G} {r : ℕ} [IsNoetherian (Poly V) M]
  (hn : Normal s η) (hρ : Covers s ρ) (ha : d.Algebraic)
  (hm : power M (output C xs) r = ⊥)

include hr hc ha hm in
theorem below_pair {Y : (full s O).K} {w : MarkedCycle}
    (hy : (Y,w) ∈ paired s O k η) (h : (associated J hρ).value (v ∘ ρ) ≤ Y)
    (hw : ∀ i : O.points, forget w i ≤ 1) :
    ((associated J hρ).value (v ∘ ρ),((J.reduced hn).associated hρ).value (v ∘ ρ))
      ∈ paired s O k η ∧
    ((J.reduced hn).associated hρ).value (v ∘ ρ) ≤ w ∧
    ∀ n < r, ∀ i : O.points, FibreAdmissible (d.layer (preserve d xs) n) (O.matrix i) := by
  have hb (i : O.points) : (full s O).weak Y i ≤ 1 := by
    have he : weak s O Y = forget w := paired_weak J hy
    rw [← weak_self,he]
    exact hw i
  have hl := (layers_of_le J hρ ha hm hn h hb (square_of_mem (paired_admissible hy))).2
  have hp := pair_associated J hn hr hc hρ ha hm hl
  exact ⟨hp,paired_small_le J hr hc hp hy h hb,hl⟩

include hr hc ha in
theorem smaller_eq (S : Indexed s (source C xs)) (hm : power M (input C xs) r = ⊥)
    (τ : PBP) (wp : PPSet) (b : Bool)
    (hy : ((associated S hρ).value (v ∘ ρ),SectionTen.source (τ.cycle wp).realize b)
      ∈ paired s (source C xs) k η) :
    ((S.reduced hn).associated hρ).value (v ∘ ρ) = SectionTen.source (τ.cycle wp).realize b ∧
    ∀ n < r, FibreData xs (d.layer (preserves d xs) n) := by
  have hb := (MultiplicityFree.realize (τ.cycle_multiplicity wp)).source b
  obtain ⟨hp,_,hl⟩ := below_pair S hr hc hn hρ ha hm hy le_rfl (fun i ↦ hb.weak_le_one i)
  exact ⟨paired_unique S hr hc hp hy rfl,hl⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
