import DotBias6.FeeProj
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {H : ℝ≥0 → Ω → ℝ → E}
  {σ : Ω → WithTop ℝ≥0}

theorem clock_slice (a : Index) (ω : Ω) (s : ℝ≥0) (hs : s ≤ v) :
    amplitudeClock a (fun ω s y => ‖H s ω y‖) r s ω ≤
      Tail.clock a.val r v H ω := by
  rw [amplitudeClock_eq a (fun s ω y => ‖H s ω y‖)]
  simp only [Tail.clock,← ofReal_norm,Real.norm_of_nonneg (norm_nonneg _)]
  exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hs)) le_rfl) le_rfl

theorem intensity_slice (a : Index) (r v : ℝ≥0)
    (U : (ℝ≥0 × ℝ) → ℝ → ℝ≥0∞) (hU : Measurable (Function.uncurry U)) :
    (∫⁻ p in Ioc r v ×ˢ (univ : Set (ℝ × ℝ)), U (p.1,p.2.1) p.2.2 ∂intensity a) =
      ∫⁻ q, ∫⁻ z, U q z ∂marks a
        ∂(((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc r v)).prod volume := by
  have hV : Measurable (fun p : Point => U (p.1,p.2.1) p.2.2) :=
    hU.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  rw [intensity,← Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ hV.aemeasurable]
  have hq : Measurable (fun q => ∫⁻ z, U q z ∂marks a) := hU.lintegral_prod_right'
  rw [lintegral_prod _ hq.aemeasurable]
  apply lintegral_congr
  intro s
  exact lintegral_prod _ (hV.comp measurable_prodMk_left).aemeasurable

theorem fee_clock (h : Tail.Pred F H) (hR : Measurable[F.predictable.prod (borel ℝ)]
    (fun p : (ℝ≥0 × Ω) × ℝ => R p.1.2 p.1.1 p.2))
    (hn : ∀ ω s y, 0 ≤ R ω s y) (ω : Ω)
    (hB : amplitudeClock a (fun ω s y => ‖H s ω y‖) r v ω ≤ B)
    (hA : amplitudeClock a R r v ω ≤ A)
    (hz : ∀ p : Point, p.1 ∉ Ioc r v → g (ω,p) = 0)
    (hu : ∀ p : Point, |g (ω,p)| ≤ ‖H p.1 ω p.2.1‖ * max p.2.2 0)
    (hl : 0 < l) :
    riskQ a R g l ω ≤ C a * tailSize a.val (B / ENNReal.ofReal l ^ a.val) A := by
  let x := fun q : ℝ≥0 × ℝ => ‖H q.1 ω q.2‖
  let k := fun q : ℝ≥0 × ℝ => R ω q.1 q.2
  let μ := ((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc r v)
  have hm : Measurable (fun q : ℝ≥0 × ℝ => ((q.1,ω),q.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hx : Measurable x := ((Measurable.mono h
    (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl).comp hm).norm
  have hk : Measurable k := (Measurable.mono hR
    (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl).comp hm
  have hb : (∫⁻ s, ENNReal.ofReal (x s) ^ a.val ∂μ.prod volume) ≤ B := by
    rw [lintegral_prod _ (hx.ennreal_ofReal.pow_const a.val).aemeasurable]
    simpa only [x,μ,amplitudeClock,← ofReal_norm,Real.norm_of_nonneg (norm_nonneg _)] using hB
  have ha : (∫⁻ s, ENNReal.ofReal (k s) ^ a.val ∂μ.prod volume) ≤ A := by
    rw [lintegral_prod _ (hk.ennreal_ofReal.pow_const a.val).aemeasurable]
    simpa only [k,μ,amplitudeClock,← ofReal_norm,Real.norm_of_nonneg (hn _ _ _)] using hA
  refine le_trans ?_ (scaled_fee a hx hk (fun _ => norm_nonneg _) (fun q => hn ω q.1 q.2) hb ha hl)
  let U := fun (q : ℝ≥0 × ℝ) (z : ℝ) =>
    ENNReal.ofReal (fee (x q / l * max z 0) (k q * max z 0))
  have hU : Measurable (Function.uncurry U) := by
    have hz' : Measurable (fun q : (ℝ≥0 × ℝ) × ℝ => max q.2 0) := measurable_snd.max measurable_const
    have hf := ((hx.comp measurable_fst).div_const l).mul hz'
    exact ((hf.add ((hk.comp measurable_fst).mul hz')).mul
      (hf.min measurable_const)).ennreal_ofReal
  have hE := intensity_slice a r v U hU
  change _ ≤ ∫⁻ q, ∫⁻ z, U q z ∂marks a ∂μ.prod volume
  rw [← hE]
  rw [← lintegral_indicator (show MeasurableSet (Ioc r v ×ˢ (univ : Set (ℝ × ℝ))) from measurableSet_Ioc.prod MeasurableSet.univ)]
  apply lintegral_mono
  intro p
  dsimp only
  by_cases hs : p.1 ∈ Ioc r v
  · rw [indicator_of_mem (show p ∈ Ioc r v ×ˢ (univ : Set (ℝ × ℝ)) from ⟨hs,trivial⟩)]
    change _ ≤ ENNReal.ofReal (fee (x (p.1,p.2.1) / l * max p.2.2 0) (tiltB R (ω,p)))
    exact ENNReal.ofReal_le_ofReal (fee_mono (by positivity)
      ((div_le_div_of_nonneg_right (hu p) hl.le).trans_eq (by unfold x;ring))
      (mul_nonneg (hn _ _ _) (le_max_right ..)))
  · simp [hz p hs,fee]

#print axioms clock_slice
#print axioms fee_clock
end DotBias6
