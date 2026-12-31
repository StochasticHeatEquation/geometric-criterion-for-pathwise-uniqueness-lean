import L43L17.Return
import L43L17.WhiteStop
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


variable {l t : ℝ≥0} {f : ℝ≥0 × ℝ → ℝ}
    {G : ℝ≥0 → Ω → ℝ → ℝ} [F.IsRightContinuous]

open TopologicalSpace

def scale (a : ℝ) (G : ℝ≥0 → Ω → ℝ → ℝ) : ℝ≥0 → Ω → ℝ → ℝ :=
  fun t z y => a * G t z y

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem pred_scale (a : ℝ) (hg : PredictableField F G) : PredictableField F (scale a G) := by
  unfold PredictableField at *
  exact measurable_const.mul hg

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem local_scale (a : ℝ) (hl : LocallySquareIntegrable P G) :
    LocallySquareIntegrable P (scale a G) := by
  intro t
  filter_upwards [hl t] with z hz
  have h (s : ℝ) : spatialEnergy (scale a G) z s = ‖a^2‖ₑ * spatialEnergy G z s := by
    simp only [spatialEnergy,scale,mul_pow,eNorm_mul]
    exact lintegral_const_mul' _ _ eNorm_ne_top
  unfold pathEnergy at *
  simp_rw [h]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  exact ENNReal.mul_ne_top eNorm_ne_top hz

omit m in
theorem scale_stop (a : ℝ) (G : ℝ≥0 → Ω → ℝ → ℝ) (τ : Ω → WithTop ℝ≥0) :
    zeroExtendField (stopField τ (scale a G)) = fun p => a * zeroExtendField (stopField τ G) p := by
  funext p
  simp only [zeroExtendField,stopField,scale]
  split_ifs <;> simp

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem window_scale (W : WhiteNoise P F) (a : ℝ) (hg : PredictableField F G)
    {τ : Ω → WithTop ℝ≥0} (hs : IsStoppingTime F τ)
    (h : MemLp (zeroExtendField (stopField τ G)) 2 (volume.prod (P.prod volume)))
    (ha : MemLp (zeroExtendField (stopField τ (scale a G))) 2 (volume.prod (P.prod volume)))
    (t : ℝ≥0) :
    integralUpTo W ((pred_scale a hg).stopField hs) ha t =
      a • integralUpTo W (hg.stopField hs) h t := by
  unfold integralUpTo predictableIntegral
  rw [← map_smul]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp ha 0 t).toLp _ = a • (timeWindow_memLp h 0 t).toLp _
  apply Lp.ext
  filter_upwards [(timeWindow_memLp ha 0 t).coeFn_toLp,(timeWindow_memLp h 0 t).coeFn_toLp,
    Lp.coeFn_smul a ((timeWindow_memLp h 0 t).toLp _)] with p h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2]
  simp only [smul_eq_mul,zeroExtendField,timeWindow,stopField,scale]
  split_ifs <;> simp

theorem physical_scale (W : WhiteNoise P F) (a : ℝ)
    (hp : PredictableField F G) (hl : LocallySquareIntegrable P G) :
    ∀ᵐ z ∂P, ∀ r, localIntegral W (pred_scale a hp) (local_scale a hl) r z =
      a * localIntegral W hp hl r z := by
  let hn (n : ℕ) := hp.isStoppingTime_energyStop n
  let hm (n : ℕ) := hp.memLp_energyStop (P:=P) n
  have ha (n : ℕ) : MemLp (zeroExtendField (stopField (energyStop G n) (scale a G)))
      2 (volume.prod (P.prod volume)) := by
    rw [scale_stop]; exact (hm n).const_mul a
  have eq (t : ℝ≥0) :
      ∀ᵐ z ∂P, localIntegral W (pred_scale a hp) (local_scale a hl) t z =
        a * localIntegral W hp hl t z := by
    filter_upwards [(hl.isLocalizingSequence hp).tendsto_top,
      ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W hp hl (hn n) (hm n) t,
      ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W (pred_scale a hp)
        (local_scale a hl) (hn n) (ha n) t,
      ae_all_iff.mpr fun n => Lp.coeFn_smul a (integralUpTo W (hp.stopField (hn n)) (hm n) t)]
      with z hz hu hv hw
    obtain ⟨n,h⟩ := (hz.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    rw [hu n h.le,hv n h.le,window_scale W a hp (hn n) (hm n) (ha n) t]
    exact hw n
  filter_upwards [ae_all_iff.mpr fun n => eq (denseSeq ℝ≥0 n)] with z hz t
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W (pred_scale a hp) (local_scale a hl)).1.1 z)
    (continuous_const.mul ((localIntegral_spec W hp hl).1.1 z)) (funext hz)) t

theorem physical_white (W : WhiteNoise P F) (hz : G 0 = 0)
    (hi : WhiteRead45 (Shift.white W l) G I) :
    ∃ (hg : PredictableField F (scale (Real.sqrt 2) (restore l G)))
      (hl : LocallySquareIntegrable P (scale (Real.sqrt 2) (restore l G))),
    ∀ᵐ z ∂P, ∀ r, I r z = localIntegral W hg hl (l+r) z - localIntegral W hg hl l z := by
  have h := hi
  obtain ⟨hp,hL,_⟩ := hi
  have p' := restore_pred (P:=P) (F:=F) (l:=l) hp
  have l' := restore_square l hz hL
  have hw : WhiteRead45 W (restore l G) (fun r z => Real.sqrt 2 * localIntegral W p' l' r z) :=
    ⟨p',l',rfl⟩
  rw [← restore_shift l hz] at h
  refine ⟨pred_scale _ p',local_scale _ l',?_⟩
  filter_upwards [white_relative45 hw h,physical_scale W (Real.sqrt 2) p' l'] with z he hs r
  rw [hs (l+r),hs l]
  exact he r

end DS5.RealRows.Same43
