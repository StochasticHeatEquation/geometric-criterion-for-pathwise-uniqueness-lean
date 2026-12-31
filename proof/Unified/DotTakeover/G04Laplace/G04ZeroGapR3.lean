import Unified.DotTakeover.G04Laplace.G04ZeroCommonR6
import Unified.DotTakeover.G04Laplace.G04DualZeroIntegralR4
import Unified.DotTakeover.G04Laplace.G04DualCompareDefectR3
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1300000
namespace G04.Dual.Grid
open CompareBound

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {u : Paths.Field Ω} {v : Paths.Field E}
    {η σ : E → WithTop ℝ≥0} {R T : ℝ≥0} {B : Set Ω}
    {α γ ε L C q K : ℝ} {b : Branch} {μ : Iterate.Space} {J : E → List Hit} [G.IsRightContinuous]

theorem zeroDualKernel_meas (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) (he : 0 < ε) :
    Measurable (fun z : E × (ℝ × ℝ) => zeroDualRead P B u ((R:ℝ)-z.2.1).toNNReal
      (fun x => (v z.2.1.toNNReal z.1 x:ℝ)) b ε z.2.2) := by
  let Z := (E × (ℝ × ℝ)) × Ω
  have hU : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hu' : Measurable (fun z : Z => (u ((R:ℝ)-z.1.2.1).toNNReal z.2 z.1.2.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hU.comp
      (((measurable_const.sub measurable_fst.snd.fst).real_toNNReal.prodMk measurable_snd).prodMk measurable_fst.snd.snd))
  have hΦ : Measurable (fun z : Z => ((z.1.1,z.1.2.1),z.2)) :=
    (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd
  have hw : Measurable (fun z : Z => physicalZeroWeight u v R z.1.2.1 z.1.1 z.2) :=
    @Measurable.comp _ _ _ _ _ _ (fun w : (E × ℝ) × Ω => physicalZeroWeight u v R w.1.2 w.1.1 w.2)
     (fun z : Z => ((z.1.1,z.1.2.1),z.2)) (physicalZeroWeight_meas hu hv) hΦ
  have hsym : Measurable (fun z : Z => b.symbol ε (u ((R:ℝ)-z.1.2.1).toNNReal z.2 z.1.2.2:ℝ)) := by
    have hm := (symbol_clipped_meas b he).comp hu'
    have hmap : (fun x => b.symbol ε (max x 0)) ∘ (fun z : Z => (u ((R:ℝ)-z.1.2.1).toNNReal z.2 z.1.2.2:ℝ)) =
        fun z : Z => b.symbol ε (u ((R:ℝ)-z.1.2.1).toNNReal z.2 z.1.2.2:ℝ) := by
      funext z
      change b.symbol ε (max (u ((R:ℝ)-z.1.2.1).toNNReal z.2 z.1.2.2:ℝ) 0) = _
      rw [max_eq_left (NNReal.coe_nonneg _)]
    exact hmap ▸ hm
  exact ((hw.ennreal_ofReal).mul hsym.ennreal_ofReal).lintegral_prod_right' (ν:=P.restrict B)

theorem zero_read_gap (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField G.predictable v)
    (he : 0 < ε) (hq : b.index < q) (hq2 : q ≤ 2) (ζ : E) (p : ℝ × ℝ) :
    let D := zeroDualRead P B u ((R:ℝ)-p.1).toNNReal (fun x => (v p.1.toNNReal ζ x:ℝ)) b ε p.2
    let A := physicalUncutRead P B u v R b.index ζ p
    D ≤ A ∧ A ≤ D+ENNReal.ofReal (b.gapConst q*ε^(q-b.index))*
      (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)^q) ∂P) := by
  intro D A
  let W (ω : Ω) := physicalZeroWeight u v R p.1 ζ ω
  let U (ω : Ω) := (u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)
  let M := ENNReal.ofReal (b.gapConst q*ε^(q-b.index))
  have hWn (ω : Ω) := physicalZeroWeight_bounds (u:=u) (v:=v) (R:=R) p.1 ζ ω
  have hUn (ω : Ω) : 0 ≤ U ω := NNReal.coe_nonneg _
  have hsym (ω : Ω) : 0 ≤ b.symbol ε (U ω) := Weights.symbol_nonneg b ε (hUn ω)
  have hU : Measurable U := (field_slice_meas hu ((R:ℝ)-p.1).toNNReal).comp measurable_prodMk_right
  have hW : Measurable W := by
    apply zeroLaplace_meas
    · exact field_slice_meas hu ((R:ℝ)-p.1).toNNReal
    · exact (physical_field_meas hv ζ).comp measurable_prodMk_left
  have hDfac (ω : Ω) : ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω)) =
      ENNReal.ofReal (W ω*b.symbol ε (U ω)) :=
    (ENNReal.ofReal_mul (hWn ω).1).symm
  have hDmeas : Measurable (fun ω => ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω))) := by
    have hsymm := (symbol_clipped_meas b he).comp hU
    have hh : (fun x => b.symbol ε (max x 0)) ∘ U = fun ω => b.symbol ε (U ω) := by
      funext ω; change b.symbol ε (max (U ω) 0) = _; rw [max_eq_left (hUn ω)]
    exact hW.ennreal_ofReal.mul ((hh ▸ hsymm).ennreal_ofReal)
  refine ⟨?_,?_⟩
  · change (∫⁻ ω in B, ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω)) ∂P) ≤
      ∫⁻ ω in B, ENNReal.ofReal (W ω*(U ω)^b.index) ∂P
    apply lintegral_mono
    intro ω
    change ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω)) ≤ ENNReal.ofReal (W ω*(U ω)^b.index)
    rw [hDfac]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_nonneg.mp (b.gap he hq hq2 (hUn ω)).1) (hWn ω).1)
  · change (∫⁻ ω in B, ENNReal.ofReal (W ω*(U ω)^b.index) ∂P) ≤
      (∫⁻ ω in B, ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω)) ∂P)+M*(∫⁻ ω, ENNReal.ofReal ((U ω)^q) ∂P)
    calc
      _ ≤ ∫⁻ ω in B, ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω)) +
          M*ENNReal.ofReal ((U ω)^q) ∂P := by
        apply lintegral_mono
        intro ω
        change ENNReal.ofReal (W ω*(U ω)^b.index) ≤ ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω))+M*ENNReal.ofReal ((U ω)^q)
        have hh : W ω*(U ω)^b.index = W ω*b.symbol ε (U ω) + W ω*((U ω)^b.index-b.symbol ε (U ω)) := by ring
        rw [hh,ENNReal.ofReal_add (mul_nonneg (hWn ω).1 (hsym ω))
          (mul_nonneg (hWn ω).1 (b.gap he hq hq2 (hUn ω)).1),← hDfac]
        gcongr
        exact weighted_gap_le b he hq hq2 (hUn ω) (hWn ω).1 (hWn ω).2
      _ = (∫⁻ ω in B, ENNReal.ofReal (W ω)*ENNReal.ofReal (b.symbol ε (U ω)) ∂P)+M*(∫⁻ ω in B, ENNReal.ofReal ((U ω)^q) ∂P) := by
        rw [lintegral_add_left hDmeas,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self

end G04.Dual.Grid
#print axioms G04.Dual.Grid.zeroDualKernel_meas
#print axioms G04.Dual.Grid.zero_read_gap
