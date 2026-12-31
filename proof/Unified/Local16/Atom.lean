import Unified.Local16.TimeSimple
import Unified.BridgeCompensated

/-! Identification at every positive time on a single event. A compensated
integral has precisely the value of its kernel at the unique mark, and no
jump on an empty fibre. No continuity hypothesis on the kernel in time. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

def fibre (t : ℝ≥0) := {p : Point | p.1 = t}

theorem time_dirac {N : Measure Point} {p : Point} (hp : 1 ≤ N {p})
    (ht : N (fibre p.1) ≤ 1) : N.restrict (fibre p.1) = Measure.dirac p := by
  have hs : {p} ⊆ fibre p.1 := singleton_subset_iff.mpr rfl
  have he := ae_eq_of_subset_of_measure_ge hs (ht.trans hp)
    (measurableSet_singleton p).nullMeasurableSet (ne_top_of_le_ne_top ENNReal.one_ne_top ht)
  have hp' : N {p} = 1 := le_antisymm ((measure_mono hs).trans ht) hp
  rw [← Measure.restrict_congr_set he, Measure.restrict_singleton, hp', one_smul]

theorem time_cases :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (D.N ω).restrict (fibre t) = 0 ∨
      ∃ p : Point, p.1 = t ∧ D.N ω {p} ≠ 0 ∧ (D.N ω).restrict (fibre t) = Measure.dirac p := by
  filter_upwards [time_simple D, D.unit_atoms] with ω hs ha
  intro t ht
  by_cases hz : D.N ω (fibre t) = 0
  · exact Or.inl (Measure.restrict_eq_zero.mpr hz)
  right
  have hex : ∃ p ∈ fibre t, 1 ≤ D.N ω {p} := by
    by_contra hn
    exact hz (measure_eq_zero_iff_ae_notMem.mpr
      (ha.mono fun p hp h => hn ⟨p,h,hp⟩))
  obtain ⟨p,hp,h⟩ := hex
  change p.1 = t at hp
  subst t
  exact ⟨p,rfl,ne_of_gt (lt_of_lt_of_le zero_lt_one h),time_dirac h (hs _ ht)⟩

theorem fibre_clip {N : Measure Point} {t : ℝ≥0}
    (h : N.restrict (fibre t) = 0 ∨
      ∃ p : Point, p.1 = t ∧ N {p} ≠ 0 ∧ N.restrict (fibre t) = Measure.dirac p)
    (a : Index) (H : Point → ℝ) :
    ∀ᶠ n : ℕ in atTop, (∫ q in (exhaustion a n).carrier ∩ fibre t, clipMark n (H q) ∂N) =
      ∫ q in fibre t, H q ∂N := by
  classical
  rcases h with hz | ⟨p,_,_,he⟩
  · exact Eventually.of_forall fun n => by
      rw [← Measure.restrict_restrict (exhaustion a n).measurable, hz]
      simp
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by simp)
  filter_upwards [eventually_ge_atTop i,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |H p|)] with n hn hb
  have hp : p ∈ (exhaustion a n).carrier := monotone_spanningSets _ hn hi
  rw [← Measure.restrict_restrict (exhaustion a n).measurable, he,
    restrict_dirac, ite_eq_left hp, integral_dirac, integral_dirac, clipMark, min_eq_right (abs_le.mp hb).2,
    max_eq_right (abs_le.mp hb).1]

variable {D} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem integral_fibre_limit (hg : MarkedPredictable F g)
    (hi : IsIntegral D (fun ω p => g (ω,p)) I) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t ≤ T →
      Tendsto (fun r => I t ω - I r ω) (𝓝[<] t) (𝓝 (∫ p in fibre t, g (ω,p) ∂D.N ω)) := by
  obtain ⟨j,hj,hu⟩ := ucp_subsequence
    (f := fun n t ω => primitive a (D.N ω) (fun p => g (ω,p)) n t) (g := I) (T := T) (hi T)
  filter_upwards [hu, D.finite_on_exhaustion, time_cases D] with ω hw hf hc
  intro t ht hT
  let H := fun p => g (ω,p)
  have hm : Measurable H := hg.measurable.comp (measurable_prodMk_left (x := ω))
  have hz := hj.tendsto_atTop.eventually (fibre_clip (hc t ht) a H)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))
  obtain ⟨n,hn,hjn,hen⟩ := (hw.and (hz.and he)).exists
  have hl := primitive_jump (a := a) (n := j n) (hf _).ne hm t
  rw [show {q : Point | q.1 = t} = fibre t from rfl, hjn] at hl
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hl (ε/3) (by positivity)] with r hr h
  have hr' := hn r ((show r < t from hr).le.trans hT)
  have ht' := hn t hT
  rw [Real.dist_eq, abs_lt] at h ⊢
  dsimp only [H] at h
  constructor <;> linarith [(abs_le.mp hr').1, (abs_le.mp hr').2, (abs_le.mp ht').1,
    (abs_le.mp ht').2]

theorem compensated_fibre [F.IsComplete P] (hi : Compensated D g I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun r => I t ω - I r ω) (𝓝[<] t) (𝓝 (∫ p in fibre t, g (ω,p) ∂D.N ω)) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    integral_fibre_limit hi.predictable hi.isIntegral (n : ℝ≥0)] with ω hw
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact hw n t ht hn.le

end Unified.Local16
