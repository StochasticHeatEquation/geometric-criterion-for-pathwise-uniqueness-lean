import Unified.Theory10.Bound
import Unified.LipEnergy
import Unified.LipIndex

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem power_eq (h : PredictableField F u) (S : ℝ≥0) (ω : Ω) :
    power S univ u ω = pathEnergy u S ω := by
  let μ := ((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 S)
  have he : box S univ = μ.prod volume := by
    unfold μ
    rw [box,timeSpace,← Measure.prod_restrict,Measure.restrict_univ]
  have hm : Measurable (vecTest u ω) := (vec_meas (H := u) h).comp measurable_prodMk_left
  rw [power,he,lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ)).aemeasurable,
    pathEnergy,Unified.Clock.time_comap]
  simp only [spatialEnergy,Real.toNNReal_coe,eNorm_pow,vecTest,μ]

theorem box_mono (hS : S ≤ T) (U : Set ℝ) : box S U ≤ box T U :=
  Measure.restrict_mono_set _ (show Ioc 0 S ×ˢ U ⊆ Ioc 0 T ×ˢ U from
    fun _ e => ⟨⟨e.1.1,e.1.2.trans hS⟩,e.2⟩)

def pairStop (u v : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) := energyStop u n ⊓ energyStop v n

theorem pair_stop [F.IsRightContinuous] (hu : PredictableField F u) (hv : PredictableField F v)
    (n : ℕ) : IsStoppingTime F (pairStop u v n) :=
  (hu.isStoppingTime_energyStop n).min (hv.isStoppingTime_energyStop n)

theorem stopped_power (hτ : IsStoppingTime F τ) (h : PredictableField F u)
    {n : ℕ} (hle : τ ≤ energyStop u n) (S : ℝ≥0) (ω : Ω) :
    power S univ (stopField τ u) ω ≤ n := by
  rw [power_eq (h.stopField hτ)]
  refine le_trans ?_ (energy_bound u n S ω)
  rw [← stopField_stopField hle]
  unfold pathEnergy spatialEnergy
  apply lintegral_mono
  intro s
  apply lintegral_mono
  intro y
  generalize stopField (energyStop u n) u = g
  unfold stopField
  split
  · exact le_rfl
  simp

theorem sub_pred (hu : PredictableField F u) (hv : PredictableField F v) :
    PredictableField F (u-v) := Measurable.sub hu hv

theorem pair_bound [F.IsRightContinuous] (hu : PredictableField F u) (hv : PredictableField F v)
    (n : ℕ) (S : ℝ≥0) (ω : Ω) :
    power S univ (stopField (pairStop u v n) (u-v)) ω ≤ 2 * n + 2 * (n:ℝ≥0∞) := by
  let σ := pairStop u v n
  have ht := pair_stop hu hv n
  have hx := stopped_power ht hu (show σ ≤ energyStop u n from inf_le_left) S ω
  have hy := stopped_power ht hv (show σ ≤ energyStop v n from inf_le_right) S ω
  have hz : stopField σ (u-v) = stopField σ u - stopField σ v := by
    funext s w y
    simp only [stopField,Pi.sub_apply]
    split <;> simp
  have hm : Measurable (vecTest (stopField σ u) ω) :=
    (vec_meas (H := stopField σ u) (hu.stopField ht)).comp measurable_prodMk_left
  rw [show pairStop u v n = σ from rfl,hz]
  unfold power at *
  refine (lintegral_mono (fun p => sub_sq (vecTest (stopField σ u) ω p)
    (vecTest (stopField σ v) ω p))).trans ?_
  rw [lintegral_add_left (show Measurable (fun p => 2 * ‖vecTest (stopField σ u) ω p‖ₑ ^ 2) from
    measurable_const.mul (hm.eNorm.pow_const (2 : ℕ))),
    lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
  exact add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _)

omit [IsProbabilityMeasure P] in
theorem pair_cover (hu : PredictableField F u) (hv : PredictableField F v)
    (hf : Square P T univ u) (hg : Square P T univ v) :
    ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) ≤ pairStop u v n ω := by
  have aux (w : ℝ≥0 → Ω → ℝ → ℝ) (hw : PredictableField F w)
      (ω : Ω) (hω : MemLp (vecTest w ω) 2 (box T univ)) :
      ∀ᶠ n in atTop, (T : WithTop ℝ≥0) ≤ energyStop w n ω := by
    have he : pathEnergy w T ω ≠ ∞ := by
      rw [← power_eq hw,power,← lp_sq hω.aestronglyMeasurable]
      exact ENNReal.pow_ne_top hω.eLpNorm_lt_top.ne
    obtain ⟨i,hi⟩ := ENNReal.exists_nat_gt he
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hst,hl⟩
    exact hi.not_ge ((Nat.cast_le.mpr hn).trans (hl.le.trans (pathEnergy_mono _ _ hst.le)))
  filter_upwards [hf,hg] with ω h1 h2
  obtain ⟨n,hn,hk⟩ := ((aux u hu ω h1).and (aux v hv ω h2)).exists
  exact ⟨n,le_min hn hk⟩

end Unified.Theory10
