import Unified.DotTakeover.G04Laplace.G04RawDensityTimeR3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid

variable {E : Type} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mE} {v : Paths.Field E} {σ : E → WithTop ℝ≥0} {T : ℝ≥0} {α : ℝ} [G.IsRightContinuous]

def liveClockRead (v : Paths.Field E) (σ : E → WithTop ℝ≥0) (α : ℝ) (z : E × ℝ) : ℝ≥0∞ :=
  {p : E × ℝ | 0 < p.2 ∧ (p.2.toNNReal:WithTop ℝ≥0) ≤ σ p.1}.indicator
    (fun z => ∫⁻ x, ENNReal.ofReal ((v z.2.toNNReal z.1 x:ℝ)^α)) z

theorem liveClockRead_meas (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ) :
    Measurable (liveClockRead v σ α) := by
  have hm := ((jointDualField_meas hv).pow_const α).ennreal_ofReal.lintegral_prod_right' (ν:=(volume:Measure ℝ))
  have hS : MeasurableSet {p : E × ℝ | 0 < p.2 ∧ (p.2.toNNReal:WithTop ℝ≥0) ≤ σ p.1} := by
    have hmap : Measurable (fun z : E × ℝ => (z.2.toNNReal,z.1)) :=
      measurable_snd.real_toNNReal.prodMk measurable_fst
    have h0 : MeasurableSet {p : ℝ≥0 × E | 0 < p.1 ∧ (p.1:WithTop ℝ≥0) ≤ σ p.2} :=
      (predictable_le_ambient G) _ (predictable_stochasticInterval hs)
    convert hmap h0 using 1
    ext p
    exact (Real.toNNReal_pos).symm.and Iff.rfl
  exact hm.indicator hS

theorem liveClockRead_integral (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ) :
    (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, liveClockRead v σ α (ζ,s) ∂Q) =
      ∫⁻ ζ, occ α v σ T ζ univ ∂Q := by
  rw [lintegral_lintegral_swap (μ:=volume.restrict (Ioc (0:ℝ) (T:ℝ))) (ν:=Q)
    (f:=fun s ζ => liveClockRead v σ α (ζ,s)) ((liveClockRead_meas hv hs).comp measurable_swap).aemeasurable]
  apply lintegral_congr
  intro ζ
  let A : Set ℝ := {s | 0 < s ∧ (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ}
  have hA : MeasurableSet A := by
    have h0 : MeasurableSet {p : ℝ≥0 × E | 0 < p.1 ∧ (p.1:WithTop ℝ≥0) ≤ σ p.2} :=
      (predictable_le_ambient G) _ (predictable_stochasticInterval hs)
    have hm : Measurable (fun s : ℝ => (s.toNNReal,ζ)) := measurable_real_toNNReal.prodMk measurable_const
    convert hm h0 using 1
    ext s
    exact Real.toNNReal_pos.symm.and Iff.rfl
  have he (s : ℝ) : liveClockRead v σ α (ζ,s) =
    A.indicator (fun s => ∫⁻ x, ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α)) s := by
    unfold liveClockRead
    by_cases hs' : s ∈ A
    · rw [indicator_of_mem hs',indicator_of_mem (show (ζ,s) ∈ {p : E × ℝ | 0 < p.2 ∧ (p.2.toNNReal:WithTop ℝ≥0) ≤ σ p.1} from hs')]
    · rw [indicator_of_notMem hs',indicator_of_notMem (show (ζ,s) ∉ {p : E × ℝ | 0 < p.2 ∧ (p.2.toNNReal:WithTop ℝ≥0) ≤ σ p.1} from hs')]
  have hdomain : A ∩ Ioc (0:ℝ) (T:ℝ) = Ioc (0:ℝ) (endTime T σ ζ:ℝ) := by
    ext s
    change (0 < s ∧ (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ) ∧ (0 < s ∧ s ≤ (T:ℝ)) ↔
      0 < s ∧ s ≤ (endTime T σ ζ:ℝ)
    constructor
    · rintro ⟨⟨hp,hl⟩,_,ht⟩
      exact ⟨hp,Real.toNNReal_le_iff_le_coe.mp (live_endTime (Real.toNNReal_le_iff_le_coe.mpr ht) ζ hl)⟩
    · rintro ⟨hp,he⟩
      have h := Real.toNNReal_le_iff_le_coe.mpr he
      exact ⟨⟨hp,(WithTop.coe_le_coe.mpr h).trans (endTime_le_stop ζ)⟩,hp,
        he.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
  simp_rw [he]
  rw [lintegral_indicator hA,Measure.restrict_restrict hA,hdomain,occ_power_iterated hv ζ]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.liveClockRead_meas
#print axioms G04.Dual.Grid.liveClockRead_integral
