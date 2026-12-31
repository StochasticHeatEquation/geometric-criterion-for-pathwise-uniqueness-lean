import KilledMass45
import Unified.MildWalshRestart
import Actual.Local

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Stable (Index MarkedPRM Compensated)
set_option maxHeartbeats 800000

abbrev Noise45 (Ω : Type*) := (ℝ≥0 → Ω → ℝ → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F} {W : WhiteNoise P F}
    {l r t T : ℝ≥0} {c u v H K : ℝ≥0 → Ω → ℝ → ℝ}
    {f : ℝ≥0 × ℝ → ℝ} {I J : ℝ≥0 → Ω → ℝ}

def stable45 (D : MarkedPRM a P F) : Noise45 Ω :=
  fun H J => Compensated D (Local16.driver (fun ω s y => H s ω y)) J

def segment45 (l r : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if s ∈ Ioc l r then c s ω y * u s ω y * f (s,y) else 0

/-- Physical locality on (l,r], formulated only for the already
specified noise. It is proved below for each of the two readings. -/
def Local45 (P : Measure Ω) (R : Noise45 Ω) :=
  ∀ {l r : ℝ≥0}, l ≤ r → ∀ {H K : ℝ≥0 → Ω → ℝ → ℝ} {I J : ℝ≥0 → Ω → ℝ},
    R H J → R K I →
    (∀ s ω y, K s ω y = if s ∈ Ioc l r then H s ω y else 0) →
    ∀ᵐ ω ∂P, I r ω = J r ω - J l ω

omit [IsProbabilityMeasure P] in
theorem pred45 (p : PredictableField F c) (q : PredictableField F u)
    (hf : Measurable f) (t : ℝ≥0) : PredictableField F (integrand45 t c u f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  exact Measurable.ite (ht (show MeasurableSet (Ioc 0 t) from measurableSet_Ioc))
    ((Measurable.mul p q).mul (hf.comp (ht.prodMk measurable_snd))) measurable_const

variable [F.IsComplete P] [F.IsRightContinuous]

theorem stable_local45 (D : MarkedPRM a P F) : Local45 P (stable45 D) := by
  intro l r hl H K I J hj hi he
  unfold stable45 at hj hi
  have h := (hj.after l).sub (hj.after r)
  have eq : (Stable.futureSet l univ).indicator (Local16.driver (fun ω s y => H s ω y)) -
      (Stable.futureSet r univ).indicator (Local16.driver (fun ω s y => H s ω y)) =
      Local16.driver (fun ω s y => K s ω y) := by
    funext z
    simp only [Pi.sub_apply,indicator,Stable.futureSet,mem_ofPred_eq,mem_univ,and_true,
      Local16.driver,he,mem_Ioc]
    split_ifs <;> first | (solve | simp) | grind
  rw [eq] at h
  filter_upwards [hi.unique h] with ω hw
  simpa only [Pi.sub_apply,min_eq_left hl,min_self,sub_self,sub_zero] using hw r

theorem white_local45 (W : WhiteNoise P F) : Local45 P (WhiteRead45 W) := by
  intro l r hl H K I J hj hi he
  obtain ⟨p,b,rfl⟩ := hj
  obtain ⟨q,d,rfl⟩ := hi
  have h := isStoppingTime_const F l
  have h1 := Gaussian.local_after (τ := fun _ => l) W h p b
  have h2 := SHEClosed.Actual.white_local W q
    (Gaussian.after_pred (τ := fun _ => l) h p) d (Gaussian.after_local (fun _ => l) b)
    (isStoppingTime_const F r) (fun s ω y _ hs => by
      simp [he,Gaussian.after,WithTop.coe_le_coe.mp hs]) r
  filter_upwards [h1,h2] with ω hω kω
  rw [kω le_rfl,hω r,min_eq_right hl,mul_sub]

theorem stable_exists45 (D : MarkedPRM a P F) (p : PredictableField F c)
    (q : PredictableField F u) (hm : Measurable f) (hf : ∀ z, ‖f z‖ ≤ 1)
    (ht : t ≤ T) (ho : Ordered45 P T u v) (hr : Root45 P a.val T c v) :
    ∃ J, stable45 D (integrand45 t c u f) J ∧ Martingale J F P ∧
      J 0 =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, IsCadlag (fun r => J r ω) := by
  let H := fun ω s y => integrand45 t c u f s ω y
  have hp : Stable.MarkedPredictable F (Local16.driver H) :=
    Stable.predictable_lift (H := H) (pred45 p q hm t)
  have ha := zero_lt_one.trans a.property.1
  have hc : Stable.LocalCost a P (Local16.driver H) := by
    intro r
    have hfin := root_bound45 ha ht hf ho hr r
    have m1 := (Local16.clock_meas a hp r).pow_const (1/a.val)
    filter_upwards [ae_lt_top m1 hfin.ne] with ω hw
    have h : Stable.amplitudeClock a H 0 r ω < ∞ := by
      by_contra! h
      rw [top_le_iff.mp h, ENNReal.top_rpow_of_pos (one_div_pos.mpr ha)] at hw
      exact lt_irrefl _ hw
    unfold Local16.driver
    rw [Stable.spent_amplitude (H := H) a ω r (hp.measurable.comp measurable_prodMk_left)]
    exact ENNReal.mul_lt_top (BridgeScale.C_lt_top a) h
  obtain ⟨J,hJ,_⟩ := (D.exists_compensated_iff hp).mpr hc
  refine ⟨J,hJ,?_⟩
  have he := driver45 (U := Set.univ) (c := c) (fun _ _ _ hn => (hn trivial).elim) t u f
  have hJ' : Compensated D (markPart t univ (Ioi 0) (scalarRead (backward c f) u)) J := by
    rw [he]
    exact hJ
  exact jump_true45 (U := univ) (fun _ _ _ hn => (hn trivial).elim) ht hf ho hr hJ'

theorem white_exists45 (W : WhiteNoise P F) (p : PredictableField F c)
    (q : PredictableField F u) (hm : Measurable f) (hf : ∀ z, ‖f z‖ ≤ 1)
    (ht : t ≤ T) (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    ∃ J, WhiteRead45 W (integrand45 t c u f) J ∧ Martingale J F P ∧
      J 0 =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, IsCadlag (fun r => J r ω) := by
  let H := integrand45 t c u f
  have hp : PredictableField F H := pred45 p q hm t
  have hl : LocallySquareIntegrable P H := by
    intro r
    have hfin : (∫⁻ ω, pathEnergy H r ω ^ (1/(2:ℝ)) ∂P) < ∞ := by
      simpa only [cost_real45,← Tail.scalar_energy,Tail.energy,Tail.clock,ENNReal.rpow_two,
        H,NNReal.coe_zero] using root_bound45 (by norm_num : (0:ℝ) < 2) ht hf ho hr r
    filter_upwards [ae_lt_top (((hp.measurable_pathEnergy r).mono (F.le r) le_rfl).pow_const (1/(2:ℝ))) hfin.ne]
      with ω hw
    intro e
    rw [e,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hw
    exact lt_irrefl _ hw
  let J := fun s ω => Real.sqrt 2 * localIntegral W hp hl s ω
  have hj : WhiteRead45 W H J := ⟨hp,hl,rfl⟩
  exact ⟨J,hj,white_true45 ht hf ho hr hj⟩

end Unified.Theory10.Window
