import SHEUnified.PoissonMass
import Unified.Theory14.DualTime

open MeasureTheory MeasurableSpace ProbabilityTheory Set Unified.Theory14
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified
variable {M Ω : Type} [MeasurableSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {v : ℝ} {N : Ω → Measure (ℝ × M)}

/-- The event of a multiple raw atom in a finite mark window.
This definition makes sense before any support has been identified. -/
def rawMultiple (N : Ω → Measure (ℝ × M)) (B : Set M) (t : ℝ≥0) : Set Ω :=
  {ω | ∃ p : ℝ × M, p.2 ∈ B ∧ 0 < p.1 ∧ p.1 ≤ (t : ℝ) ∧ 1 < N ω {p}}

theorem raw_multiple_null (h : PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η) N)
    {B : Set M} (mb : MeasurableSet B) (fb : η B < ∞) (t : ℝ≥0) :
    P (rawMultiple N B t) = 0 := by
  have hz : rawMultiple N B 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ω ⟨p,_,hp,ht,_⟩
    exact hp.not_ge ht
  apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp
  rw [← measureReal_empty (μ := P),← hz]
  apply Unified.Stable.Laplace.bisect (L := NNReal.toReal)
    (f := fun r => P.real (rawMultiple N B r)) NNReal.continuous_coe (fun _ _ h => h)
    (show 0 ≤ t from bot_le) (η.real B ^ 2)
  intro x y _ hxy
  have hle : (x : ℝ) ≤ (y : ℝ) := hxy
  let W := Ioc (x : ℝ) (y : ℝ) ×ˢ B
  have mw : MeasurableSet W := measurableSet_Ioc.prod mb
  have bound : ((volume.restrict (Ioc 0 v)).prod η) W ≤
      ENNReal.ofReal ((y : ℝ) - x) * η B := by
    unfold W
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,← Real.volume_Ioc]
    exact mul_le_mul_left (measure_mono inter_subset_left) _
  have fin : ENNReal.ofReal ((y : ℝ) - x) * η B < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top fb
  have sub : rawMultiple N B x ⊆ rawMultiple N B y := by
    rintro ω ⟨p,hp,h0,hx,hm⟩
    exact ⟨p,hp,h0,hx.trans hle,hm⟩
  have cov : rawMultiple N B y ⊆ rawMultiple N B x ∪ {ω | 1 < N ω W} := by
    rintro ω ⟨p,hp,h0,hy,hm⟩
    by_cases hx : p.1 ≤ (x : ℝ)
    · exact Or.inl ⟨p,hp,h0,hx,hm⟩
    have mem : p ∈ W := ⟨⟨lt_of_not_ge hx,hy⟩,hp⟩
    exact Or.inr (hm.trans_le (measure_mono (singleton_subset_iff.mpr mem)))
  obtain ⟨mc,ver,law⟩ := poisson_mass_count h mw (bound.trans_lt fin).ne
  have prob := Dual.poisson_tail mc law ver
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono sub)),sub_le_iff_le_add,add_comm]
  refine (measureReal_mono cov).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (prob.trans ?_)))
  refine (pow_le_pow_left₀ measureReal_nonneg (ENNReal.toReal_mono fin.ne bound) 2).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hle),measureReal_def]
  ring

theorem poisson_mass_simple (h : PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η) N) :
    ∀ᵐ ω ∂P, ∀ p, N ω {p} ≤ 1 := by
  let Z : Set (ℝ × M) := (Ioc 0 v)ᶜ ×ˢ univ
  have mz : MeasurableSet Z := measurableSet_Ioc.compl.prod MeasurableSet.univ
  have null : ((volume.restrict (Ioc 0 v)).prod η) Z = 0 := by
    unfold Z
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc.compl]
    simp
  obtain ⟨mc,ver,law⟩ := poisson_mass_count h mz (by rw [null]; exact ENNReal.zero_ne_top)
  have zero : ∀ᵐ ω ∂P, massCount N Z ω = 0 := by
    apply (mem_ae_iff_prob_eq_one (mc (measurableSet_singleton 0))).mpr
    rw [← Measure.map_apply mc (measurableSet_singleton 0),law,null]
    simp [poissonMeasure_singleton]
  have good (n k : ℕ) := measure_eq_zero_iff_ae_notMem.mp
    (raw_multiple_null h (measurableSet_spanningSets η n) (measure_spanningSets_lt_top η n) (k : ℝ≥0))
  filter_upwards [zero,ver,ae_all_iff.mpr fun n => ae_all_iff.mpr (good n)] with ω h0 hv hg
  intro p
  by_cases hp : p.1 ∈ Ioc 0 v
  · obtain ⟨k,hk⟩ := exists_nat_gt p.1
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets η n by
      rw [iUnion_spanningSets]; exact mem_univ _)
    have bound : p.1 ≤ ((k : ℝ≥0) : ℝ) := by simpa using hk.le
    exact le_of_not_gt fun bad => hg n k ⟨p,hn,hp.1,bound,bad⟩
  have mem : p ∈ Z := ⟨hp,mem_univ _⟩
  rw [h0,Nat.cast_zero] at hv
  exact (measure_mono_null (singleton_subset_iff.mpr mem) hv).le.trans zero_le_one

/-- Input on the actual singleton support of the random measure.
Neither the point representation nor simplicity is imposed on the law. -/
theorem timed_poisson_input [StandardBorelSpace M]
    (h : PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η) N) :
    Nonempty (Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) (massPoints N)) := by
  exact poisson_mass_input h (poisson_mass_simple h)

end SHEUnified
