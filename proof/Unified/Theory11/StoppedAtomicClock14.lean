import Unified.Theory11.StoppedAtomicScalar14
import Unified.Theory11.AtomicHilbertSelection14
import Unified.TailLocality
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Tail
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.StoppedSquare
variable {Ω E : Type*} {ι : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {r T : ℝ≥0}

theorem lintegral_clock_right (g : ℝ → ℝ≥0∞)
    (hf : (∫⁻ s, g s ∂(volume : Measure ℝ)) ≠ ∞) (u : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 => ∫⁻ s in Ioc (0:ℝ) (t:ℝ), g s) (𝓝[>] u)
      (𝓝 (∫⁻ s in Ioc (0:ℝ) (u:ℝ), g s)) := by
  let μ := (volume : Measure ℝ).withDensity g
  let S : ℝ≥0 → Set ℝ := fun t => Ioc 0 (t:ℝ)
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity hf
  have hS : (⋂ t > u, S t) = S u := by
    ext x
    simp only [mem_iInter,S,mem_Ioc]
    constructor
    · intro h
      have h0 := h (u+1) (by simp)
      refine ⟨h0.1,le_of_not_gt fun hx => ?_⟩
      have hxu : u < x.toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr hx
      obtain ⟨v,hv,hvx⟩ := exists_between hxu
      exact (not_lt_of_ge (h v hv).2)
        (lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hvx) (Real.coe_toNNReal _ h0.1.le).le)
    · rintro ⟨h0,hx⟩ t ht
      exact ⟨h0,hx.trans (NNReal.coe_le_coe.mpr ht.le)⟩
  have h := tendsto_measure_biInter_gt (μ:=μ) (s:=S) (a:=u)
    (fun _ _ => measurableSet_Ioc.nullMeasurableSet)
    (fun _ _ _ hij => Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hij))
    ⟨u+1,by simp,measure_ne_top μ _⟩
  rw [hS] at h
  simpa only [Function.comp_def,S,μ,withDensity_apply _ measurableSet_Ioc] using h

theorem window_pred (hp : Pred F H) : Pred F (window r T H) := by
  have hh := hp.mask_window (G:=univ) (r:=r) MeasurableSet.univ T
  have he : mask univ (window r T H) = window r T H := by funext t ω y; simp [mask]
  rwa [he] at hh

theorem norm_energy_adapted (hp : Pred F H) : Adapted F (energy H) := by
  have hn : SheTheorem.PredictableField F (fun t ω y => ‖H t ω y‖) :=
    hp.comp (f:=norm) continuous_norm.measurable
  intro t
  have he : energy H t = SheTheorem.pathEnergy (fun t ω y => ‖H t ω y‖) t := by
    funext ω
    unfold energy SheTheorem.pathEnergy SheTheorem.spatialEnergy
    apply lintegral_congr
    intro s
    apply lintegral_congr
    intro y
    rw [Real.eNorm_of_nonneg (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rw [he]
  exact hn.measurable_pathEnergy t

theorem window_clock_right (hp : Pred F H) (ω : Ω)
    (hf : clock 2 r T H ω ≠ ∞) (u : ℝ≥0) :
    Tendsto (fun t => energy (window r T H) t ω) (𝓝[>] u)
      (𝓝 (energy (window r T H) u ω)) := by
  let K := window r T H
  let g : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ‖K s.toNNReal ω y‖ₑ ^ (2:ℕ)
  have hk : Measurable (fun p : ℝ × ℝ => K p.1.toNNReal ω p.2) :=
    (window_pred hp (r:=r) (T:=T)).meas.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable g := (hk.eNorm.pow_const 2).lintegral_prod_right'
  have he : (∫⁻ s, g s) = clock 2 r T H ω := by
    rw [clock_two,windowEnergy,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioc (r:ℝ) T
    · have ht : s.toNNReal ∈ Ioc r T := ⟨Real.lt_toNNReal_iff_coe_lt.mpr hs.1,
        Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      simp [g,K,window,hs,show r < s.toNNReal ∧ s.toNNReal ≤ T from ht]
    · have ht : s.toNNReal ∉ Ioc r T := fun h =>
        hs ⟨Real.lt_toNNReal_iff_coe_lt.mp h.1,Real.toNNReal_le_iff_le_coe.mp h.2⟩
      simp [g,K,window,hs,show ¬(r < s.toNNReal ∧ s.toNNReal ≤ T) from ht]
  exact lintegral_clock_right g (he ▸ hf) u

theorem hit_energy_eq {A : ℝ≥0 → Ω → ℝ≥0∞} (hmono : Monotone (fun s => A s ω))
    (hc : ∀ u : ℝ≥0, Tendsto (fun s => A s ω) (𝓝[>] u) (𝓝 (A u ω))) (hcap : ClockCap A) (T : ℝ≥0) (d : ℝ≥0∞) :
    A (hit A T d ω) ω = min (A T ω) d := by
  by_cases h : A T ω ≤ d
  · have hh : hit A T d ω = T := le_antisymm (hit_le ..) (le_of_not_gt fun hg => by
      obtain ⟨u,hu,hb⟩ := (hit_lt (X:=A) (ω:=ω) (b:=d) le_rfl).mp hg
      exact hb.not_ge ((hmono hu.le).trans h))
    rw [hh,min_eq_left h]
  have hh : d ≤ A (hit A T d ω) ω := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hc _) ?_
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (hit A T d ω))] with s hs
    by_cases ht : s ≤ T
    · obtain ⟨v,hv,hb⟩ := (hit_lt (X:=A) (ω:=ω) (b:=d) ht).mp hs
      exact hb.le.trans (hmono hv.le)
    · exact (lt_of_not_ge h).le.trans (hmono (le_of_not_ge ht))
  exact le_antisymm (le_min (hmono (hit_le ..)) (hcap ..))
    ((min_le_right ..).trans hh)

theorem clock_hit_exact (hp : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞)
    (d : ℝ≥0∞) :
    ∀ᵐ ω ∂P, clock 2 r (hit (energy (window r T H)) T d ω) H ω =
      min (clock 2 r T H ω) d := by
  filter_upwards [hf] with ω hw
  let A := energy (window r T H)
  have he := hit_energy_eq (A:=A) (ω:=ω) (energy_mono _ ω)
    (window_clock_right hp ω hw) (energy_cap _) T d
  simp only [A,energy_window_eq,min_eq_left (hit_le ..),min_self,← clock_two] at he
  exact he
end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.lintegral_clock_right
#print axioms SHEG14.StoppedSquare.norm_energy_adapted
#print axioms SHEG14.StoppedSquare.window_clock_right
#print axioms SHEG14.StoppedSquare.clock_hit_exact
