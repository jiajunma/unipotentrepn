import CombUnipotent.Orbit.Eigenflag.SaturationKernel
import CombUnipotent.Orbit.Eigenflag.ProjectedPowerBound
import CombUnipotent.Orbit.Eigenflag.ProjectedCommonSection
import CombUnipotent.Orbit.Eigenflag.LocalSpecialLength

/-! # The full special length of the closure of a projected graph family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {A K σ : Type} [CommRing A] [Field K] [Algebra K A]
  {ι : Type*} {s : A} {n : ℕ}
  {v : A →ₐ[K] (ι → MvPowerSeries σ K)}
  {g : MvPowerSeries σ K →ₐ[K] A} {j : σ}

/-- With no surviving graph the projected ring is zero. -/
theorem projected_empty [IsEmpty ι] (v : A →ₐ[K] (ι → MvPowerSeries σ K)) :
    Subsingleton (A ⧸ RingHom.ker v.toRingHom) := by
  constructor
  intro a b
  apply Ideal.kerLiftAlg_injective v
  exact funext fun i ↦ isEmptyElim i

/-- Pass from the original ring to its image on the branches.
A single scalar prime remains if at least one branch survives.
The localized length there counts branches, including collisions. -/
theorem saturated_graph_length [Finite ι] [Nonempty ι] [Finite σ]
    (hv : power_bound v.toRingHom s n)
    (hs : ∀ i, v s i = X j)
    (hc : ∀ a i l, X j ∣ v a i - v a l)
    (hg : common_section v.toRingHom g.toRingHom) :
    special_length (Ideal.Quotient.mk (RingHom.ker v.toRingHom) s) (Nat.card ι) := by
  classical
  let q := Ideal.Quotient.mkₐ K (RingHom.ker v.toRingHom)
  let f := Ideal.kerLiftAlg v
  let p := (Ideal.span {q s} : Ideal (A ⧸ RingHom.ker v.toRingHom)).radical
  have hi : Function.Injective f := Ideal.kerLiftAlg_injective v
  have hb : power_bound f.toRingHom (q s) n := projected_power_bound hv
  have hs' : ∀ i, f (q s) i = X j := hs
  have hc' (a) (i l : ι) : X j ∣ f a i - f a l := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hc x i l
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hk : p = (Ideal.span {X j}).comap ((Pi.evalAlgHom K _ i).comp f).toRingHom :=
    graph_scalar_radical (f := f.toRingHom) hi hb hs' (scalar_prime j) hc' i
  have hp : p.IsPrime := by
    rw [hk]
    have := scalar_prime (K := K) j
    exact Ideal.comap_isPrime _ _
  have hse := projected_common_section (v := v) (g := g) hg
  obtain ⟨e,he,_⟩ := split_residue (g := q.comp g) hk (fun z ↦ hse z i)
  have hq (x) (l : ι) : e (Ideal.Quotient.mk p x) = Ideal.Quotient.mk _ (f x l) := by
    rw [he]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hc' x i l))
  have : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _
  have hn : (X j : MvPowerSeries σ K) ≠ 0 := by
    intro h
    have hz := congrArg (coeff (Finsupp.single j 1)) h
    simp [coeff_X] at hz
  exact ⟨⟨p,hp⟩,rfl,graph_special_length hi hb hs' hn e hq⟩

end BMSZ.Orbit.Eigenflag
