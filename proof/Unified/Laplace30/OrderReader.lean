import Unified.Laplace30.OrderPair

/-! A single pushforward from the physical noise to its record is used for
both coordinates of an ordered pair. This also covers a zero increment. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed Reader)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {α γ : ℝ} {b : Fixed α} {d : Driver P F α}
    {U : State → Paths.Process Ω} {μ ν : State} {B : Set ℝ}

def oneOn (B : Set ℝ) := B.indicator (fun _ => (1:ℝ))

theorem oneOn_test (hb : MeasurableSet B) : Test (oneOn B) 1 := by
  refine ⟨measurable_const.indicator hb,?_,?_⟩ <;> intro x <;>
    by_cases hx : x ∈ B <;> simp [oneOn,hx]

theorem obs_one (hb : MeasurableSet B) (μ : State) :
    obs (oneOn B) μ = μ.toMeasure.real B := by
  rw [obs,oneOn,integral_indicator hb,setIntegral_const,smul_eq_mul,mul_one]

theorem heat_one (hb : MeasurableSet B) :
    heatValue T ν (oneOn B) = ∫ z, (∫ a in B, heatKernel T (z-a)) ∂ν.toMeasure := by
  rw [heat_flip]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ B <;> simp [oneOn,hx]

theorem Physical.weighted (h : Physical d b γ U)
    (a : Admissible α γ) (c : ContinuousPairs.{w} α γ)
    (ht : 0 < T) (ho : μ.toMeasure ≤ ν.toMeasure)
    (hb : MeasurableSet B) (ψ : State → ℝ) (mψ : Measurable ψ)
    (bψ : ∀ η, ψ η ∈ Icc (0:ℝ) 1)
    (dψ : ∀ x y : State, x.toMeasure ≤ y.toMeasure → ψ y ≤ ψ x) :
    (∫ ω, ψ (U μ T ω) * ((U ν T ω).toMeasure.real B - (U μ T ω).toMeasure.real B) ∂P) ≤
      (∫ z, (∫ t in B, heatKernel T (z-t)) ∂(ν.toMeasure - μ.toMeasure)) *
        ∫ ω, ψ (U μ T ω) ∂P := by
  let ρ : State := ⟨ν.toMeasure - μ.toMeasure,inferInstance⟩
  have eq : μ + ρ = ν := by
    apply Subtype.ext
    change μ.toMeasure + ρ.toMeasure = ν.toMeasure
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le ho
  obtain ⟨u,hu⟩ := h (μ+ρ)
  obtain ⟨v,hv⟩ := h μ
  have g := oneOn_test hb
  have H := (ordinary_order a hu hv ht (c hu hv T ht) _ g.measurable g.nonneg
    ⟨1,g.bound⟩ ψ mψ (fun η => (bψ η).1) ⟨1,fun η => (bψ η).2⟩
    (fun x y le => dψ y x le)).2
  rw [eq,heat_one hb] at H
  refine le_trans (le_of_eq ?_) H
  apply integral_congr_ae
  filter_upwards [gap_obs (h.ordered ho) T g] with ω hw
  rw [hw,obs_one hb,obs_one hb,mul_comm]

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} {r : Reader E} {A : Ω → E}

def onRecord (r : Reader E) (A : Ω → E) : State → Paths.Process Ω :=
  fun μ t ω => (r (μ,A ω)).val t

theorem record_meas (hr : Measurable r) (μ : State) (T : ℝ≥0) :
    Measurable (fun e => (r (μ,e)).val T) :=
  ((measurable_pi_apply T).comp measurable_subtypeVal).comp
    (hr.comp (measurable_const.prodMk measurable_id))

theorem weighted_on_record (hr : Measurable r) (ha : MeasurePreserving A P ρ)
    (h : Physical d b γ (onRecord r A))
    (a : Admissible α γ) (c : ContinuousPairs.{w} α γ)
    (ht : 0 < T) (ho : μ.toMeasure ≤ ν.toMeasure)
    (hb : MeasurableSet B) (ψ : State → ℝ) (mψ : Measurable ψ)
    (bψ : ∀ η, ψ η ∈ Icc (0:ℝ) 1)
    (dψ : ∀ x y : State, x.toMeasure ≤ y.toMeasure → ψ y ≤ ψ x) :
    (∫ e, ψ ((r (μ,e)).val T) *
      (((r (ν,e)).val T).toMeasure.real B - ((r (μ,e)).val T).toMeasure.real B) ∂ρ) ≤
      (∫ z, (∫ t in B, heatKernel T (z-t)) ∂(ν.toMeasure - μ.toMeasure)) *
        ∫ e, ψ ((r (μ,e)).val T) ∂ρ := by
  have mm : Measurable (fun η : State => η.toMeasure.real B) :=
    ((Measure.measurable_coe hb).comp measurable_subtypeVal).ennreal_toReal
  have mw := mψ.comp (record_meas hr μ T)
  have md := (mm.comp (record_meas hr ν T)).sub (mm.comp (record_meas hr μ T))
  rw [← ha.map_eq]
  refine le_trans (le_of_eq (integral_map ha.measurable.aemeasurable
    (mw.mul md).aestronglyMeasurable)) ?_
  exact (h.weighted a c ht ho hb ψ mψ bψ dψ).trans_eq
    (congrArg (fun y : ℝ => (∫ z, (∫ t in B, heatKernel T (z-t))
      ∂(ν.toMeasure - μ.toMeasure)) * y)
      (integral_map ha.measurable.aemeasurable mw.aestronglyMeasurable).symm)

theorem record_value (hr : Measurable r) (ha : MeasurePreserving A P ρ)
    (h : Physical d b γ (onRecord r A))
    (ht : 0 < T) {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ : State) :
    value (laws P (onRecord r A) T) f μ =
      ∫ e, Real.exp (-obs f ((r (μ,e)).val T)) ∂ρ := by
  rw [law_value ht (h.heat μ) hf]
  rw [← ha.map_eq]
  exact (integral_map ha.measurable.aemeasurable
    (hf.obs_meas.neg.exp.comp (record_meas hr μ T)).aestronglyMeasurable).symm

theorem StartConvex.chord {G : State → ℝ} (h : StartConvex G)
    (μ ν : State) (z : ℝ≥0) (hz : z ≤ 1) :
    G (μ+z • ν) ≤ (1-(z:ℝ))*G μ + (z:ℝ)*G (μ+ν) := by
  have he : 1-z+z = 1 := tsub_add_cancel_of_le hz
  have he' : (1-z) • μ + z • (μ+ν) = μ + z • ν := by
    rw [smul_add,← add_assoc,← add_smul,he,one_smul]
  have q := h μ (μ+ν) _ _ he
  rw [he',NNReal.coe_sub hz,NNReal.coe_one] at q
  exact q

end Unified.Laplace30.DualOrder
