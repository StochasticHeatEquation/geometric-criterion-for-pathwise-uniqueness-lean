import Unified.DotTakeover.G04Laplace.G04ZeroGapR3
import Unified.DotTakeover.G04Laplace.G04ZeroFubiniR8
import Unified.DotTakeover.G04Laplace.G04WindowActualR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {u : Paths.Field Ω} {v : Paths.Field E}
    {V : Paths.Process E} {η : E → WithTop ℝ≥0} {R T : ℝ≥0} {B : Set Ω}
    {α γ ε L C q K : ℝ} {b : Branch} {μ : Iterate.Space} {J : E → List Hit} [G.IsRightContinuous]

theorem actual_zero_gap (hu : Paths.PredictableField F.predictable u)
    (raw : Raw Q G μ V v η J α γ b ε L C T) (hTR : T ≤ R)
    (hq : b.index < q) (hqα : q < α) (hK : 0 ≤ K)
    (hmom : ∀ᵐ p ∂(volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤ ENNReal.ofReal K) :
    let σ := first η T α v C
    let D := zeroDualPhysical P Q B u v σ R T b α ε
    let F' := zeroForwardTarget P Q B u v σ R T α b.index
    D ≤ F' ∧ F' ≤ D+ENNReal.ofReal (b.gapConst q*ε^(q-b.index))*ENNReal.ofReal K*ENNReal.ofReal C ∧
      F' ≠ ∞ ∧ D ≠ ∞ := by
  intro σ D F'
  have hj := zero_le_one.trans (branch_index_one_le b)
  have hq2 := hqα.le.trans raw.alpha.2
  let E' := ENNReal.ofReal (b.gapConst q*ε^(q-b.index))*ENNReal.ofReal K
  let f (ζ : E) (p : ℝ × ℝ) := physicalUncutRead P B u v R b.index ζ p
  let g (ζ : E) (p : ℝ × ℝ) := zeroDualRead P B u ((R:ℝ)-p.1).toNNReal
    (fun x => (v p.1.toNNReal ζ x:ℝ)) b ε p.2
  have hcap (ζ : E) : occ α v σ T ζ univ ≤ ENNReal.ofReal C :=
    first_cap (η:=η) (T:=T) (v:=v) (B:=C) (zero_lt_one.trans raw.alpha.1).le ζ
  have hf (ζ : E) : IsFiniteMeasure (occ α v σ T ζ) := ⟨(hcap ζ).trans_lt ENNReal.ofReal_lt_top⟩
  have hD : D = ∫⁻ ζ, ∫⁻ p, g ζ p ∂occ α v σ T ζ ∂Q := rfl
  have hF : F' = ∫⁻ ζ, ∫⁻ p, f ζ p ∂occ α v σ T ζ ∂Q :=
    zeroForward_occ_read hu raw.predictable raw.stopped.stopping
  have hle : D ≤ F' := by
    rw [hD,hF]
    exact lintegral_mono fun ζ => lintegral_mono fun p =>
      (zero_read_gap hu raw.predictable raw.eps.1 hq hq2 ζ p).1
  have hg : Measurable (fun z : E × (ℝ × ℝ) => g z.1 z.2) :=
    zeroDualKernel_meas hu raw.predictable raw.eps.1
  have hgi : Measurable (fun ζ => ∫⁻ p, g ζ p ∂occ α v σ T ζ) :=
    finiteKernel_lintegral_meas_general (occFinite α v σ T hf) (occFinite_meas raw.predictable raw.stopped.stopping hf) _ hg
  have hbound : F' ≤ D+E'*ENNReal.ofReal C := by
    rw [hF,hD]
    calc
      _ ≤ ∫⁻ ζ, (∫⁻ p, g ζ p ∂occ α v σ T ζ)+E'*ENNReal.ofReal C ∂Q := by
        apply lintegral_mono
        intro ζ
        calc
          _ ≤ ∫⁻ p, g ζ p+E' ∂occ α v σ T ζ := by
            apply lintegral_mono_ae
            filter_upwards [reflected_moment_occ hu hTR (hj.trans hq.le) hmom ζ] with p hp
            refine (zero_read_gap hu raw.predictable raw.eps.1 hq hq2 ζ p).2.trans ?_
            change _ ≤ g ζ p + E'
            unfold E'
            gcongr
            exact hp.2
          _ = (∫⁻ p, g ζ p ∂occ α v σ T ζ)+E'*occ α v σ T ζ univ := by
            have hslice : Measurable (g ζ) :=
              @Measurable.comp _ _ _ _ _ _ (fun z : E × (ℝ × ℝ) => g z.1 z.2)
                (fun p : ℝ × ℝ => (ζ,p)) hg measurable_prodMk_left
            rw [lintegral_add_left hslice,lintegral_const]
          _ ≤ _ := by
            change (∫⁻ p, g ζ p ∂occ α v σ T ζ)+E'*occ α v σ T ζ univ ≤ (∫⁻ p, g ζ p ∂occ α v σ T ζ)+E'*ENNReal.ofReal C
            gcongr; exact hcap ζ
      _ = _ := by rw [lintegral_add_left hgi,lintegral_const,measure_univ,mul_one]
  have hFcap : F' ≤ ENNReal.ofReal (1+K)*ENNReal.ofReal C := by
    rw [hF]
    calc
      _ ≤ ∫⁻ ζ, ENNReal.ofReal (1+K)*ENNReal.ofReal C ∂Q := by
        apply lintegral_mono
        intro ζ
        calc
          _ ≤ ∫⁻ p, ENNReal.ofReal (1+K) ∂occ α v σ T ζ := by
            apply lintegral_mono_ae
            filter_upwards [reflected_moment_occ hu hTR (hj.trans hq.le) hmom ζ] with p hp
            let U (ω : Ω) := (u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)
            have hU : Measurable U := (field_slice_meas hu ((R:ℝ)-p.1).toNNReal).comp measurable_prodMk_right
            unfold f physicalUncutRead
            calc
              _ ≤ ∫⁻ ω, ENNReal.ofReal (physicalZeroWeight u v R p.1 ζ ω*U ω^b.index) ∂P :=
                setLIntegral_le_lintegral _ _
              _ ≤ _ := payoff_lintegral_bound hj hq hK (fun _ => NNReal.coe_nonneg _) hU
                (fun ω => mul_le_of_le_one_left (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
                  (physicalZeroWeight_bounds (u:=u) (v:=v) (R:=R) p.1 ζ ω).2) hp.2
          _ = ENNReal.ofReal (1+K)*occ α v σ T ζ univ := lintegral_const _
          _ ≤ _ := by
            change ENNReal.ofReal (1+K)*occ α v σ T ζ univ ≤ ENNReal.ofReal (1+K)*ENNReal.ofReal C
            gcongr; exact hcap ζ
      _ = _ := by simp
  have hfinite := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hFcap
  exact ⟨hle,hbound,hfinite,ne_top_of_le_ne_top hfinite hle⟩

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actual_zero_gap
