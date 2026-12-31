import Unified.DotTakeover.G04Laplace.G04ForwardAtLimitR1
import Unified.DotTakeover.G04Laplace.G04ClockReadR2
import Unified.DotTakeover.G04Laplace.G04ForwardZeroR3
import Unified.DotTakeover.G04Laplace.G04DualFixedActualR1
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {V : Paths.Process E} {v : Paths.Field E}
    {η σ : E → WithTop ℝ≥0} {R T : ℝ≥0} {B : Set Ω} {α γ ε L C j q K : ℝ}
    {b : Branch} {μ : Iterate.Space} {ν₀ : FiniteMeasure ℝ} {J : E → List Hit} [G.IsRightContinuous]

def zeroForwardTarget (P : Measure Ω) (Q : Measure E) (B : Set Ω)
    (u : Paths.Field Ω) (v : Paths.Field E) (σ : E → WithTop ℝ≥0)
    (R T : ℝ≥0) (α j : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then
    zeroForwardRead P B u ((R:ℝ)-s).toNNReal (fun x => (v s.toNNReal ζ x:ℝ)) α j
    else 0 ∂Q

theorem forwardZeroAt_dom (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hα : 1 ≤ α) (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (s : ℝ) (hs : 0 < s)
    (hdual : ∀ᵐ ζ ∂Q, (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ →
      (Function.leftLim (fun t => V t ζ) s.toNNReal).toMeasure =
          volume.withDensity (fun x => ENNReal.ofReal (v s.toNNReal ζ x:ℝ)) ∧
      Integrable (fun x => (v s.toNNReal ζ x:ℝ)) ∧ Integrable (fun x => (v s.toNNReal ζ x:ℝ)^α))
    (hv : Paths.PredictableField G.predictable v)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-s).toNNReal ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K)
    (n : ℕ) :
    ∀ᵐ ζ ∂Q, fixedForwardAt P B X u V σ R α j (zeroLag n) s ζ ≤
      ENNReal.ofReal (1+K)*liveClockRead v σ α (ζ,s) := by
  filter_upwards [hdual] with ζ hz
  unfold fixedForwardAt liveClockRead
  by_cases hlive : (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ
  · rw [if_pos hlive,indicator_of_mem (show (ζ,s) ∈ {p : E × ℝ | 0 < p.2 ∧ (p.2.toNNReal:WithTop ℝ≥0) ≤ σ p.1} from ⟨hs,hlive⟩)]
    obtain ⟨hd,hi,hpow⟩ := hz hlive
    have hm : Measurable (fun x => (v s.toNNReal ζ x:ℝ)) :=
      (physical_field_meas hv ζ).comp measurable_prodMk_left
    have h := actualForwardRead_zeroLag_bound (P:=P) (B:=B) (t:=((R:ℝ)-s).toNNReal) hX hu
      _ _ hm hi (fun x => NNReal.coe_nonneg _) hpow hd hα hj hq hK hmom n
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1+K),
      ofReal_integral_eq_lintegral_ofReal hpow (ae_of_all _ fun _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)] at h
    exact h
  · rw [if_neg hlive]
    exact bot_le

theorem forwardZeroAt_tendsto (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hα : 1 ≤ α) (hj : 0 ≤ j) (hq : j < q) (hq1 : 1 ≤ q) (hK : 0 ≤ K) (s : ℝ)
    (hden : ∀ᵐ ω ∂P, (X ((R:ℝ)-s).toNNReal ω).toMeasure = Paths.densityMeasure (u ((R:ℝ)-s).toNNReal ω))
    (hdual : ∀ᵐ ζ ∂Q, (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ →
      (Function.leftLim (fun t => V t ζ) s.toNNReal).toMeasure =
          volume.withDensity (fun x => ENNReal.ofReal (v s.toNNReal ζ x:ℝ)) ∧
      Integrable (fun x => (v s.toNNReal ζ x:ℝ)) ∧ Integrable (fun x => (v s.toNNReal ζ x:ℝ)^α))
    (hv : Paths.PredictableField G.predictable v)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-s).toNNReal ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    ∀ᵐ ζ ∂Q, Tendsto (fun n => fixedForwardAt P B X u V σ R α j (zeroLag n) s ζ) atTop
      (𝓝 (if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then
        zeroForwardRead P B u ((R:ℝ)-s).toNNReal (fun x => (v s.toNNReal ζ x:ℝ)) α j else 0)) := by
  filter_upwards [hdual] with ζ hz
  unfold fixedForwardAt
  by_cases hlive : (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ
  · simp only [if_pos hlive]
    obtain ⟨hd,hi,hpow⟩ := hz hlive
    have hm : Measurable (fun x => (v s.toNNReal ζ x:ℝ)) :=
      (physical_field_meas hv ζ).comp measurable_prodMk_left
    exact actualForwardRead_zeroLag hX hu hden _ _ hm hi (fun x => NNReal.coe_nonneg _) hpow hd hα hj hq hq1 hK hmom
  · simp only [if_neg hlive]
    exact tendsto_const_nhds

theorem actual_forward_zeroLag (path : Paths.PathData P F α ν₀ X u)
    (raw : Raw Q G μ V v η J α γ b ε L C T) (hT : 0 < T) (hTR : T < R)
    (hq : b.index < q) (hK : 0 ≤ K)
    (hmom : ∀ᵐ p ∂(volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤ ENNReal.ofReal K) :
    let σ := first η T α v C
    Tendsto (fun n => ∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R α b.index (zeroLag n) s)
      atTop (𝓝 (zeroForwardTarget P Q B u v σ R T α b.index)) := by
  intro σ
  have hs := raw.stopped
  have hj := zero_le_one.trans (branch_index_one_le b)
  have hq1 := (branch_index_one_le b).trans hq.le
  have hL : 0 ≤ L := by
    have hm : 0 ≤ mass μ := by rw [finite_mass_eq]; positivity
    linarith [raw.level]
  have hcap : ∀ᵐ ζ ∂Q, ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < σ ζ → t ≤ T → mass (V t ζ) ≤ L := by
    filter_upwards [raw.before_mass] with ζ hz
    intro t ht hT'
    exact (hz t (ht.trans_le (min_le_left _ _)) hT').le
  have hmom' := reflected_density_moment path.predictable hTR.le (hj.trans hq.le) hmom
  have hden := reflected_current_density path hTR
  have hdual := raw_density_time_first raw
  have hclockmeas := liveClockRead_meas (α:=α) raw.predictable hs.stopping
  have hM : Measurable (fun s => ∫⁻ ζ, liveClockRead v σ α (ζ,s) ∂Q) :=
    (hclockmeas.comp measurable_swap).lintegral_prod_right'
  have hclock : (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, liveClockRead v σ α (ζ,s) ∂Q) ≤ ENNReal.ofReal C := by
    rw [liveClockRead_integral raw.predictable hs.stopping]
    exact (lintegral_mono_ae hs.cap).trans_eq (by simp)
  have hclock' : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), (∫⁻ ζ, liveClockRead v σ α (ζ,s) ∂Q) ≠ ∞ :=
    (ae_lt_top hM (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hclock)).mono fun _ h => h.ne
  have hf (n : ℕ) : AEMeasurable (fixedForwardRead P Q B X u V σ R α b.index (zeroLag n))
      (volume.restrict (Ioc (0:ℝ) (T:ℝ))) := by
    let g (s : ℝ) := liminf (fun k => gridForwardRead P Q B X u V σ R T α b.index (zeroLag n) k s) atTop
    have hg : Measurable g := Measurable.liminf (fun k => gridForwardRead_meas path.adapted path.predictable raw.adapted α b.index k)
    apply hg.aemeasurable.congr
    filter_upwards [hmom',ae_restrict_mem measurableSet_Ioc] with s hm hss
    exact (gridForward_time_limit path.adapted path.cadlag path.predictable raw.adapted raw.paths hs.stopping
      hs.below hcap hT hTR.le (zeroLag_pos n) hL raw.alpha.1.le hj hq hK s hss hm).liminf_eq
  have hb (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      fixedForwardRead P Q B X u V σ R α b.index (zeroLag n) s ≤
        ENNReal.ofReal (1+K)*(∫⁻ ζ, liveClockRead v σ α (ζ,s) ∂Q) := by
    filter_upwards [hdual,hmom',ae_restrict_mem measurableSet_Ioc] with s hd hm hss
    change (∫⁻ ζ, fixedForwardAt P B X u V σ R α b.index (zeroLag n) s ζ ∂Q) ≤ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (forwardZeroAt_dom path.adapted path.predictable raw.alpha.1.le hj hq hK s hss.1 hd raw.predictable hm n)
  unfold zeroForwardTarget
  apply tendsto_lintegral_of_dominated_convergence'
    (fun s => ENNReal.ofReal (1+K)*(∫⁻ ζ, liveClockRead v σ α (ζ,s) ∂Q)) hf hb
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hclock)
  · filter_upwards [hmom',hden,hdual,hclock',ae_restrict_mem measurableSet_Ioc] with s hm hd hdu hcf hss
    change Tendsto (fun n => ∫⁻ ζ, fixedForwardAt P B X u V σ R α b.index (zeroLag n) s ζ ∂Q) atTop _
    have hmeas (n : ℕ) : AEMeasurable (fixedForwardAt P B X u V σ R α b.index (zeroLag n) s) Q := by
      let f (ζ : E) := liminf (fun k => gridForwardAt P B X u V σ R T α b.index (zeroLag n) k s ζ) atTop
      have hf : Measurable f := Measurable.liminf
        (fun k => gridForwardAt_meas path.adapted path.predictable raw.adapted hs.stopping k s)
      apply hf.aemeasurable.congr
      exact (gridForwardAt_limit path.adapted path.cadlag path.predictable raw.adapted raw.paths hs.stopping
        hs.below hcap hT hTR.le (zeroLag_pos n) hL raw.alpha.1.le hj hq hK s hss hm).mono
        fun ζ hζ => hζ.liminf_eq
    apply tendsto_lintegral_of_dominated_convergence'
      (fun ζ => ENNReal.ofReal (1+K)*liveClockRead v σ α (ζ,s)) hmeas
      (fun n => forwardZeroAt_dom path.adapted path.predictable raw.alpha.1.le hj hq hK s hss.1 hdu raw.predictable hm n)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcf
    · exact forwardZeroAt_tendsto path.adapted path.predictable raw.alpha.1.le hj hq hq1 hK s hd hdu raw.predictable hm

end G04.Dual.Grid
#print axioms G04.Dual.Grid.forwardZeroAt_dom
#print axioms G04.Dual.Grid.forwardZeroAt_tendsto
#print axioms G04.Dual.Grid.actual_forward_zeroLag
