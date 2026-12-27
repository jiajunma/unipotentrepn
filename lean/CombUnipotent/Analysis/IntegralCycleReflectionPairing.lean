import CombUnipotent.Analysis.IntegralCycleReflectionDiagonal

/-!
# Simultaneous readings of the full and marked classes

The relation below records the matching line data before either projection.
It is closed under addition and hence applies to the full ideal filtration.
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

def paired (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) (k : Kind) (η : G →* ℂ) :
    AddSubmonoid ((full s O).K × MarkedCycle) :=
  AddSubmonoid.closure {p | ∃ (i : O.points) (e : Datum s (O.matrix i)) (E : ILS),
    Fits C (O.matrix i) E ∧ MYD.Typed k E ∧ Nonempty (Reading s (O.matrix i) E η e.action) ∧
      p = (atom e,generator E)}

theorem paired_admissible {p : (full s O).K × MarkedCycle} (hp : p ∈ paired s O k η) :
    p.1 ∈ admissibleCone s O := by
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,e,E,_,_,_,rfl⟩ := hx
    exact atom_mem e
  | zero => exact (admissibleCone s O).zero_mem
  | add x y _ _ hx hy => exact (admissibleCone s O).add_mem hx hy

theorem pair_sum {ι : Type*} (S : Finset ι) {X : ι → (full s O).K} {Y : ι → MarkedCycle}
    (h : ∀ j ∈ S, (X j,Y j) ∈ paired s O k η) :
    (∑ j ∈ S, X j,∑ j ∈ S, Y j) ∈ paired s O k η := by
  have he : (∑ j ∈ S, (X j,Y j)) = (∑ j ∈ S, X j,∑ j ∈ S, Y j) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
    rw [Prod.snd_sum]
  rw [← he]
  exact (paired s O k η).sum_mem h

variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {ρ : K → G} {r : ℕ} [FiniteDimensional ℂ V]
  (J : Indexed s O) (hn : Normal s η) (hr : Graded.Realizes C k) (hc : Correction s η)

include hc hr in
theorem pair_reduced [Module.Finite (Poly V) M] (ha : d.Algebraic)
    (had : ∀ i : O.points, FibreAdmissible d (O.matrix i)) :
    ((reduced J).value d,(J.reduced hn).value d) ∈ paired s O k η := by
  change (∑ i : O.points, term d i,∑ i, J.term η d i) ∈ paired s O k η
  apply pair_sum
  intro i _
  obtain ⟨L⟩ := splitting hr (J.slice i) (O.column i i.prop).nilpotent hn hc ha (had i)
  rw [split_both J ha hr i L]
  exact (paired s O k η).sum_mem (fun j _ ↦ AddSubmonoid.subset_closure
    ⟨i,L.e j,L.mark j,L.fits j,L.typed j,⟨L.read j⟩,rfl⟩)

include hc hr in
theorem pair_associated [IsNoetherian (Poly V) M] (hρ : Covers s ρ) (ha : d.Algebraic)
    (hm : power M (output C xs) r = ⊥)
    (had : ∀ n < r, ∀ i : O.points, FibreAdmissible (d.layer (preserve d xs) n) (O.matrix i)) :
    ((associated J hρ).value (v ∘ ρ),((J.reduced hn).associated hρ).value (v ∘ ρ))
      ∈ paired s O k η := by
  let A := ((associated J hρ).via ρ)
  let B := (((J.reduced hn).associated hρ).via ρ)
  have hv : A.valid v := valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,v,rfl,d,ha⟩
  have hw : B.valid v := hv
  have hs := preserve d xs
  change (A.value v,B.value v) ∈ _
  rw [Associated.powers hv hs r hm,Associated.powers hw hs r hm]
  apply pair_sum
  intro n hn'
  have : Module.Finite (Poly V) (power M (output C xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hz := layer_killed M (output C xs) n
  have hl := ha.layer hs n
  change (((reduced J).associated hρ).value (hs.action n ∘ ρ),
    ((J.reduced hn).associated hρ).value (hs.action n ∘ ρ)) ∈ _
  rw [(reduced J).thin hρ hl (Associated.valid_layer hv hs n) hz,
    (J.reduced hn).thin hρ hl (Associated.valid_layer hw hs n) hz]
  exact pair_reduced J hn hr hc hl (had n (Finset.mem_range.mp hn'))

include J
omit [FiniteDimensional ℂ V] in
theorem orbit_of_fit (i : O.points) {E : ILS} (hf : Fits C (O.matrix i) E) :
    SYD.point E.unmark = i.val :=
  ((point_iff hf (J.fits i)).mpr (fun _ _ _ ↦ rfl)).trans (J.signed i)

omit [FiniteDimensional ℂ V] in
theorem paired_weak {p : (full s O).K × MarkedCycle} (hp : p ∈ paired s O k η) :
    weak s O p.1 = forget p.2 := by
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,e,E,hf,_,_,rfl⟩ := hx
    change weak s O (atom e) = forget (generator E)
    rw [weak,LinearMap.comp_apply,weak_atom,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single,forget_generator,← orbit_of_fit J i hf]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy]

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
