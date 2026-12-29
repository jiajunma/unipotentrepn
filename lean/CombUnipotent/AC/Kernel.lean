import CombUnipotent.AC.Coinvariants

/-! # The exact kernel quotient at each joint point of regular descent -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open LinearMap

/-- The two identities on the relation submodules induce an exact
sequence with the required maps on representatives. -/
theorem exact_of_mean {i : (orbitRanks Q ys).points} {L : Subgroup G}
    (hm : HasMean s L) (hl : L ≤ At s i) : KernelExact s L i := by
  intro X Y Z _ _ _ _ _ _ ρ σ τ hp e
  let A := diffs s L ρ
  let B := diffs s L σ
  let C := diffs s L τ
  have hj : B.comap e.j = A := diff_preimage hm hl hp e.inj (fun g x ↦ e.left g x)
  have hq : B.map e.q = C := diff_image (fun g y ↦ e.right g y) e.onto L
  let j := A.mapQ B e.j hj.ge
  let q := B.mapQ C e.q (Submodule.map_le_iff_le_comap.mp hq.le)
  refine ⟨j,q,?_,?_,?_,fun _ ↦ rfl,fun _ ↦ rfl⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩ := A.mkQ_surjective x
    intro h
    apply (Submodule.Quotient.mk_eq_zero A).mpr
    rw [← hj,Submodule.mem_comap]
    exact (Submodule.Quotient.mk_eq_zero B).mp h
  · intro z
    obtain ⟨z,rfl⟩ := C.mkQ_surjective z
    obtain ⟨y,rfl⟩ := e.onto z
    exact ⟨B.mkQ y,rfl⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := A.mkQ_surjective x
    change C.mkQ (e.q (e.j x)) = 0
    rw [e.qj,map_zero]
  obtain ⟨y,rfl⟩ := B.mkQ_surjective y
  intro hy
  have hu : e.q y ∈ B.map e.q := hq.symm ▸ (Submodule.Quotient.mk_eq_zero C).mp (mem_ker.mp hy)
  obtain ⟨w,hw,he⟩ := hu
  have hj' : y-w ∈ e.j.range := by rw [e.exact,mem_ker,map_sub,he,sub_self]
  obtain ⟨x,hx⟩ := hj'
  refine ⟨A.mkQ x,?_⟩
  change B.mkQ (e.j x) = B.mkQ y
  rw [hx,map_sub,show B.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hw,sub_zero]

theorem mem_at {i : (orbitRanks Q ys).points} {g : G}
    (h : (s.rep g).conj ((orbitRanks Q ys).matrix i) = (orbitRanks Q ys).matrix i) :
    g ∈ At s i := ⟨s.compact g,Central.of_conj (s.compact g) h⟩

theorem fixes {i : (orbitRanks Q ys).points} (g : At s i) :
    (s.rep g.val).conj ((orbitRanks Q ys).matrix i) = (orbitRanks Q ys).matrix i := by
  have h := Stabilizer.fixed i g⁻¹
  rwa [Subgroup.coe_inv,inv_inv] at h

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V}

theorem kernel_le (s : Cover G Q) (t : Cover H P) (hf : f ∈ incident P Q i j) :
    s.stabilizer f ≤ At s i := by
  intro g hg
  apply mem_at
  rw [← hf.2.2]
  exact (s.stabilizer_matches t (f := f) ⟨g,hg⟩).centralizes

theorem in_chart (c : Polarized P Q xs α β) (hf : f ∈ incident P Q i j) :
    ∃ z ∈ points P Q xs β ((orbitRanks P xs).matrix j), β z = f := by
  obtain ⟨z,hz⟩ := (show f ∈ LinearMap.range β from c.onto.symm ▸ hf.1)
  refine ⟨z,⟨hz.symm ▸ hf.2.1,?_⟩,hz⟩
  rw [hz,hf.2.2]
  exact (orbitRanks Q _).column _ i.prop

/-- Exactness at an arbitrary joint point. Only the kernel fixing the
polarized map is averaged. The full orbit stabilizer need not be reductive. -/
theorem exact (hs : ClassicalCover s) (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (hf : f ∈ incident P Q i j) :
    KernelExact s (s.stabilizer f) i := by
  refine exact_of_mean ?_ (kernel_le s t hf)
  obtain ⟨z,hz,rfl⟩ := in_chart c hf
  apply has_mean hs (stabilizer_projectable m c ((orbitRanks P xs).column _ j.prop) hz)
  intro g hg v
  rw [hg]
  rfl

end BMSZ.AC.Joint
