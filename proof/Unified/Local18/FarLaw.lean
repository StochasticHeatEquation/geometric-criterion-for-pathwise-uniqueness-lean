import Unified.Local18.CutAverage

/-! Joint far measure, with physical lag and location as coordinates.
Its weight uses the actual field and only the cut up to the current time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

def farPoint (n : ℕ) (z : Ω × ℝ × ℝ) := (stepTime n-z.2.1,z.2.2)

def farSite (a b R : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  Ioc 0 (stepTime n) ×ˢ (nearWindow a b R n)ᶜ

def farCharge (X : Paths.Process Ω) (u : Paths.Field Ω) (a b R d j C : ℝ)
    (g : HeatGrid) (n : ℕ) : Ω × ℝ × ℝ → ℝ≥0∞ :=
  {z : Ω × ℝ × ℝ | z.1 ∈ cut X a b R d j C g n z.2.1.toNNReal ∧
     farPoint n z ∈ farSite a b R n}.indicator
    (fun z => (u (1-stepTime n+z.2.1).toNNReal z.1 z.2.2 : ℝ≥0∞))

def farLaw (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :=
  ((nearBase (P.restrict (lives X a b R d j C g n)) n).withDensity
    (farCharge X u a b R d j C g n)).map (farPoint n)

def heatCost (a b R : ℝ) (k : ℕ) (z : ℝ × ℝ) := windowHeat (heatWindow a b R k) z.1 z.2

def farTerm (X : Paths.Process Ω) (u : Paths.Field Ω) (a b R d j C : ℝ)
    (g : HeatGrid) (n k : ℕ) (z : Ω × ℝ × ℝ) :=
  farCharge X u a b R d j C g n z * ENNReal.ofReal (heatCost a b R k (farPoint n z))

theorem far_point_meas (n : ℕ) : Measurable (farPoint (Ω := Ω) n) := by
  unfold farPoint
  fun_prop

theorem far_site_meas (a b R : ℝ) (n : ℕ) : MeasurableSet (farSite a b R n) :=
  measurableSet_Ioc.prod measurableSet_Ioo.compl

theorem far_charge_meas (ad : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    Measurable (farCharge X u a b R d j C g n) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  apply Measurable.indicator _ ((cut_joint ad a b R d j C g n).inter
    (far_point_meas n (far_site_meas a b R n)))
  exact (hm.comp (((measurable_real_toNNReal.comp (measurable_const.add
    (measurable_fst.comp measurable_snd))).prodMk measurable_fst).prodMk
    (measurable_snd.comp measurable_snd))).coe_nnreal_ennreal

omit [IsProbabilityMeasure P] in
theorem far_law_support (ad : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    ∀ᵐ z ∂farLaw P X u a b R d j C g n,
      0 < z.1 ∧ z.1 ≤ stepTime n ∧ z.2 ∉ nearWindow a b R n := by
  have e : ∀ᵐ z ∂farLaw P X u a b R d j C g n, z ∈ farSite a b R n := by
    refine (ae_map_iff (far_point_meas n).aemeasurable (far_site_meas a b R n)).mpr ?_
    refine (ae_withDensity_iff' (far_charge_meas ad hu a b R d j C g n).aemeasurable).mpr
      (ae_of_all _ fun z hz => ?_)
    by_contra h
    apply hz
    unfold farCharge
    apply indicator_of_notMem
    exact fun hh => h hh.2
  filter_upwards [e] with z hz using ⟨hz.1.1,hz.1.2,hz.2⟩

theorem base_expand {Q : Measure Ω} {n : ℕ} {f : Ω × ℝ × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (nearBase Q n)) :
    (∫⁻ z, f z ∂nearBase Q n) =
      ∫⁻ ω, ∫⁻ s in Ioc 0 (stepTime n/2), ∫⁻ y, f (ω,s,y) ∂volume ∂volume ∂Q := by
  rw [nearBase,lintegral_prod _ hf]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with ω hw
  apply lintegral_prod
  have m : Measurable (fun y => hf.mk f (ω,y)) := hf.measurable_mk.comp measurable_prodMk_left
  exact m.aemeasurable.congr (hw.mono fun _ e => e.symm)

theorem far_expand (P : Measure Ω) (ad : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (a b R d j C : ℝ) (g : HeatGrid) (n k : ℕ) :
    (∫⁻ z, ENNReal.ofReal (heatCost a b R k z) ∂farLaw P X u a b R d j C g n) =
      ∫⁻ ω in lives X a b R d j C g n, ∫⁻ s in Ioc 0 (stepTime n/2),
        ∫⁻ y, farTerm X u a b R d j C g n k (ω,s,y) ∂volume ∂volume ∂P := by
  have m : Measurable (heatCost a b R k) := kernel_window_meas a b R k
  have w := far_charge_meas ad hu a b R d j C g n
  have f : Measurable (fun z : Ω × ℝ × ℝ => ENNReal.ofReal (heatCost a b R k (farPoint n z))) :=
    m.ennreal_ofReal.comp (far_point_meas n)
  rw [farLaw,lintegral_map m.ennreal_ofReal (far_point_meas n),
    lintegral_withDensity_eq_lintegral_mul _ w f]
  exact base_expand (w.mul f).aemeasurable

end Unified.Local18
