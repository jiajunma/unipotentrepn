import CombUnipotent.Analysis.IntegralCycleReflectionDecode

/-!
# Recovering the marked cycle from the full class on admissible data

Dedekind's independence of characters separates multiplicities at each
stabilizer. The marked cycle is therefore unique even when a constituent
occurs with multiplicity greater than one.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open scoped Classical Fibres

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {i j : O.points} {k : Kind} {η : G →* ℂ}

def lifted (e : Datum s (O.matrix i)) : groupAt s O i →* ℂ where
  toFun g := e.action g.val
  map_one' := e.action_one
  map_mul' g h := e.action_mul (central_at g) (central_at h)

theorem lifted_injective (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) (i : O.points) :
    Function.Injective (lifted (s := s) (O := O) (i := i)) := by
  intro e f he
  apply Datum.ext
  apply MonoidHom.ext
  intro g
  obtain ⟨a,ha⟩ := s.onto _ g.prop.1
  have hb : Central C (O.matrix i) (s.rep a) := ha.symm ▸ g.prop.2
  let l : groupAt s O i := ⟨a,s.compact a,hb⟩
  have h : e.action a = f.action a := DFunLike.congr_fun he l
  have hg : (⟨s.rep a,s.compact _,hb⟩ : isotropy C (O.matrix i)) = g := Subtype.ext ha
  have hz : e.twist ⟨s.rep a,s.compact _,hb⟩ = f.twist ⟨s.rep a,s.compact _,hb⟩ :=
    (unvacuum_at _ hb).symm.trans ((congrArg (s.vacuum a * ·) h).trans (unvacuum_at _ hb))
  rwa [hg] at hz

def characters (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) (i : O.points) :
    (Datum s (O.matrix i) →₀ ℂ) →ₗ[ℂ] (groupAt s O i → ℂ) :=
  Finsupp.linearCombination ℂ (fun e g ↦ lifted e g)

theorem characters_injective (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) (i : O.points) :
    Function.Injective (characters s O i) :=
  (linearIndependent_monoidHom (groupAt s O i) ℂ).comp _ (lifted_injective s O i)

def coefficients (i : O.points) :
    (full s O).K →ₗ[ℤ] (Datum s (O.matrix i) →₀ ℂ) :=
  ((characters s O i).leftInverse.restrictScalars ℤ).comp
    (LinearMap.pi fun g ↦ character (groupAt s O) (coordinates s) i g)

theorem coefficients_atom (e : Datum s (O.matrix i)) :
    coefficients i (atom e) = Finsupp.single e 1 := by
  have h : traceAt (atom e) i = characters s O i (Finsupp.single e 1) := by
    rw [characters,Finsupp.linearCombination_single,one_smul]
    exact funext (trace_atom e)
  change (characters s O i).leftInverse (traceAt (atom e) i) = _
  rw [h,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr
    (characters_injective s O i))]

theorem coefficients_other (e : Datum s (O.matrix j)) (h : i ≠ j) :
    coefficients i (atom e) = 0 := by
  have h₀ : (full s O).weak (atom e) i = 0 := by
    rw [weak_atom,Finsupp.single_eq_of_ne h]
  have he : traceAt (atom e) i = 0 := by
    funext g
    exact character_zero g ((full s O).nonneg.mp (ofAction_nonneg (line_regular e))) h₀
  change (characters s O i).leftInverse (traceAt (atom e) i) = _
  rw [he,map_zero]

variable [FiniteDimensional ℂ V] (J : Indexed s O) (hr : Graded.Realizes C k)
  (hc : Correction s η)

theorem atom_label (e : Datum s (O.matrix i)) (f : Datum s (O.matrix j)) :
    coefficients i (atom f) e = if encode J hr hc ⟨i,e⟩ = encode J hr hc ⟨j,f⟩ then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [coefficients_atom,Finsupp.single_apply,(encode_injective J hr hc).eq_iff]
  have he : encode J hr hc ⟨j,f⟩ ≠ encode J hr hc ⟨i,e⟩ := fun eq ↦
    h (congrArg Sigma.fst ((encode_injective J hr hc) eq)).symm
  rw [coefficients_other f h,ite_eq_right (Ne.symm he)]
  rfl

theorem paired_at {p : (full s O).K × MarkedCycle} (hp : p ∈ paired s O k η)
    (e : Data s O) :
    coefficients e.1 p.1 e.2 = (p.2 (encode J hr hc e) : ℂ) := by
  obtain ⟨i,e⟩ := e
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j,f,F,hf,ht,⟨R⟩,rfl⟩ := hx
    have he : F.marked = encode J hr hc ⟨j,f⟩ :=
      (Datum.independent hr (J.slice j) (O.column j j.prop).nilpotent hc f R hf ht).symm
    change coefficients i (atom f) e = (generator F (encode J hr hc ⟨i,e⟩) : ℂ)
    rw [atom_label J hr hc,generator,Finsupp.single_apply,he]
    simp
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,add_apply,hx,hy,Int.cast_add]

theorem paired_support {p : (full s O).K × MarkedCycle} (hp : p ∈ paired s O k η)
    {x : MarkedPoint} (h : x ∉ Set.range (encode J hr hc)) : p.2 x = 0 := by
  induction hp using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨j,f,F,hf,ht,⟨R⟩,rfl⟩ := hy
    have he : F.marked = encode J hr hc ⟨j,f⟩ :=
      (Datum.independent hr (J.slice j) (O.column j j.prop).nilpotent hc f R hf ht).symm
    exact Finsupp.single_eq_of_ne (fun hz ↦ h ⟨⟨j,f⟩,he.symm.trans hz.symm⟩)
  | zero => rfl
  | add x y _ _ hx hy => simp only [Prod.snd_add,add_apply,hx,hy,add_zero]

include J hr hc

theorem paired_unique {p q : (full s O).K × MarkedCycle}
    (hp : p ∈ paired s O k η) (hq : q ∈ paired s O k η) (h : p.1 = q.1) : p.2 = q.2 := by
  ext x
  by_cases hx : x ∈ Set.range (encode J hr hc)
  · obtain ⟨e,rfl⟩ := hx
    apply Int.cast_injective (α := ℂ)
    rw [← paired_at J hr hc hp,← paired_at J hr hc hq,h]
  rw [paired_support J hr hc hp hx,paired_support J hr hc hq hx]

theorem paired_iff {p q : (full s O).K × MarkedCycle}
    (hp : p ∈ paired s O k η) (hq : q ∈ paired s O k η) : p.1 = q.1 ↔ p.2 = q.2 :=
  ⟨paired_unique J hr hc hp hq,paired_eq J hr hc hp hq⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
