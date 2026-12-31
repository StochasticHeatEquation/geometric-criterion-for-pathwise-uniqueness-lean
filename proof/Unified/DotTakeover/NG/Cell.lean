import Unified.DotTakeover.NG.Bounded
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

section Step
variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} {ν : Measure B} {π : B → Ω} {τ : B → ℝ≥0}
    {H : Ω → ℝ} {Z : B → ℝ} {D : ℝ}

def cell (π : B → Ω) (τ : B → ℝ≥0) (H : Ω → ℝ) (Z : B → ℝ)
    (l r : ℝ≥0) : B → ℝ :=
  (τ ⁻¹' Ioc l r).indicator fun p => H (π p) * Z p

theorem weighted (hp : QuasiMeasurePreserving π ν P)
    (hi : Integrable Z ν) (hm : Measurable H) (hb : ∀ᵐ ω ∂P, |H ω| ≤ D) :
    Integrable (fun p => H (π p) * Z p) ν :=
  hi.bdd_mul (hm.comp_aemeasurable hp.aemeasurable).aestronglyMeasurable (hp.ae hb)

theorem cell_integrable (hp : QuasiMeasurePreserving π ν P) (ht : Measurable τ)
    (hi : Integrable Z ν) (hm : Measurable H) (hb : ∀ᵐ ω ∂P, |H ω| ≤ D) (l r : ℝ≥0) :
    Integrable (cell π τ H Z l r) ν :=
  (weighted hp hi hm hb).indicator (ht measurableSet_Ioc)

theorem cell_prod (hp : QuasiMeasurePreserving π ν P) (ht : Measurable τ)
    {G : B × ℝ → ℝ} (hi : Integrable G (ν.prod volume)) [SFinite ν]
    (hm : Measurable H) (hb : ∀ᵐ ω ∂P, |H ω| ≤ D) (l r : ℝ≥0) :
    (∫ p, cell π τ H (fun b => ∫ y, G (b,y)) l r p ∂ν) =
      ∫ p, cell (π ∘ Prod.fst) (τ ∘ Prod.fst) H G l r p ∂ν.prod volume := by
  rw [integral_prod _ (cell_integrable (hp.comp Measure.quasiMeasurePreserving_fst)
    (ht.comp measurable_fst) hi hm hb l r)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : τ p ∈ Ioc l r <;> simp [cell,indicator,h,integral_const_mul]

end Step

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : Ω → WithTop ℝ≥0} {t l r : ℝ≥0}
    {H : Ω → ℝ} {Z : Ω × ℝ → ℝ} {D : ℝ}

def clock (p : Ω × ℝ) := p.2.toNNReal

theorem clock_meas : Measurable (clock (Ω := Ω)) :=
  measurable_real_toNNReal.comp measurable_snd

theorem fst_stop (hσ : IsStoppingTime F σ) :
    QuasiMeasurePreserving Prod.fst (stopped P σ) P := by
  rw [stopped_as_restrict hσ]
  nth_rw 2 [← (show P.restrict univ = P from Measure.restrict_univ)]
  exact (Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure ℝ))).restrict
    (by simp)

theorem stopped_time (hσ : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ t) :
    ∀ᵐ p ∂stopped P σ, clock p ∈ Ioc 0 t := by
  rw [stopped_as_restrict hσ]
  filter_upwards [ae_restrict_mem ((measurableSet_lt (measurable_const (a := (0:ℝ)))
    measurable_snd).inter (cut_measurable hσ))] with p hp
  exact ⟨Real.toNNReal_pos.mpr hp.1, WithTop.coe_le_coe.mp (hp.2.trans (ht _))⟩

theorem primitive_step (hσ : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ t)
    (hi : Integrable Z (stopped P σ)) {Y : ℝ≥0 → Ω → ℝ}
    (he : ∀ v, Y v =ᵐ[P] fun ω => ∫ s in Ioc (0:ℝ) (endTime σ v ω:ℝ), Z (ω,s))
    (hlr : l ≤ r) (hm : Measurable H) (hb : ∀ᵐ ω ∂P, |H ω| ≤ D) :
    Integrable (fun ω => H ω * diff Y l r ω) P ∧
    (∫ ω, H ω * diff Y l r ω ∂P) =
      ∫ p, cell Prod.fst clock H Z l r p ∂stopped P σ := by
  let G := fun v : ℝ≥0 => (clock ⁻¹' Iic v).indicator
     (fun p : Ω × ℝ => H p.1 * Z p)
  have hg (v) : Integrable (G v) (stopped P σ) :=
    (weighted (fst_stop hσ) hi hm hb).indicator (clock_meas measurableSet_Iic)
  have hy (v) : Integrable (fun ω => H ω * Y v ω) P ∧
      (∫ ω, H ω * Y v ω ∂P) = ∫ p, G v p ∂stopped P σ := by
    obtain ⟨hi',eq⟩ := stopped_fubini hσ ht (hg v)
    suffices hh : (fun ω => H ω * Y v ω) =ᵐ[P]
        fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω:ℝ), G v (ω,s) from
      ⟨hi'.congr hh.symm,(integral_congr_ae hh).trans eq⟩
    filter_upwards [he v] with ω hv
    have e : (fun s => G v (ω,s)) = (Iic (v:ℝ)).indicator
        (fun s => H ω * Z (ω,s)) := by
      funext s
      simp only [G,indicator,mem_preimage,clock,mem_Iic,Real.toNNReal_le_iff_le_coe]
    have hc := endTime_min ht ω (v:ℝ)
    rw [Real.toNNReal_coe] at hc
    rw [hv,e,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,integral_const_mul,hc,NNReal.coe_min,min_comm]
  have hh : (fun ω => H ω * diff Y l r ω) =
      (fun ω => H ω * Y r ω - H ω * Y l ω) := by funext ω; rw [diff,mul_sub]
  rw [hh,integral_sub (hy r).1 (hy l).1,(hy r).2,(hy l).2,← integral_sub (hg r) (hg l)]
  refine ⟨(hy r).1.sub (hy l).1,integral_congr_ae (Eventually.of_forall fun p => ?_)⟩
  rcases le_or_gt (clock p) l with h|h
  · simp [G,cell,indicator,h,h.trans hlr,not_lt.mpr h]
  · by_cases h' : clock p ≤ r <;> simp [G,cell,indicator,h,h',not_le.mpr h]

end Unified.NG
