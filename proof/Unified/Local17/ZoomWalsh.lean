import Unified.Local17.ZoomL2
import Unified.MildGaussianBase

/-! Stop first in the original filtration. The image stop need not be the
canonical energy stop with the same index for the transformed field. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Shift.Transport (μ)
open Filter Topology
variable {x c : ℝ} {G H : ℝ≥0 → Ω → ℝ → ℝ}

def scaledStop (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (w : Ω) : WithTop ℝ≥0 :=
  WithTop.map (fun s => s/T) (τ w)

omit m in
theorem le_scaledStop (hT : 0 < T) (τ : Ω → WithTop ℝ≥0) (w : Ω) (t : ℝ≥0) :
    (↑t : WithTop ℝ≥0) ≤ scaledStop T τ w ↔ (↑(T*t) : WithTop ℝ≥0) ≤ τ w := by
  unfold scaledStop
  cases τ w using WithTop.recTopCoe with
  | top => exact iff_of_true le_top le_top
  | coe v =>
    change (↑t : WithTop ℝ≥0) ≤ ↑(v/T) ↔ (↑(T*t) : WithTop ℝ≥0) ≤ ↑v
    rw [WithTop.coe_le_coe,WithTop.coe_le_coe,le_div_iff₀' hT]

theorem stopping (hT : 0 < T) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    IsStoppingTime (changed F hT) (scaledStop T τ) := by
  intro t
  have e : {w | scaledStop T τ w ≤ ↑t} = {w | τ w ≤ ↑(T*t)} := by
    ext w
    simp only [mem_ofPred_eq,scaledStop]
    cases τ w using WithTop.recTopCoe with
    | top =>
      exact iff_of_false (not_le.mpr (WithTop.coe_lt_top t))
        (not_le.mpr (WithTop.coe_lt_top (T*t)))
    | coe v =>
      change (↑(v/T) : WithTop ℝ≥0) ≤ ↑t ↔ (↑v : WithTop ℝ≥0) ≤ ↑(T*t)
      rw [WithTop.coe_le_coe,WithTop.coe_le_coe,div_le_iff₀' hT]
  rw [e]
  exact hτ (T*t)

omit m in
theorem stop_zoom (hT : 0 < T) (τ : Ω → WithTop ℝ≥0)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z)) (t : ℝ≥0) (w : Ω) (z : ℝ) :
    stopField (scaledStop T τ) G t w z =
      c * stopField τ H (T*t) w (x+Real.sqrt T*z) := by
  simp only [stopField,le_scaledStop hT,mul_pos_iff_of_pos_left hT,e,mul_ite,mul_zero]

variable [IsProbabilityMeasure P]

theorem upTo_zoom (W : WhiteNoise P F) (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z))
    (h : PredictableField F H) (hi : MemLp (zeroExtendField H) 2 (μ P))
    (j : PredictableField (changed F hT) G) (hj : MemLp (zeroExtendField G) 2 (μ P)) (t : ℝ≥0) :
    integralUpTo (noise W hT x) j hj t = (factor T * c) • integralUpTo W h hi (T*t) := by
  apply predictable_zoom W hT _ (h.timeWindow 0 (T*t)) _ (j.timeWindow 0 t) _
  intro s w z
  simp only [timeWindow,mem_Ioc,mul_pos_iff_of_pos_left hT,mul_le_mul_iff_right₀ hT,e,
    mul_ite,mul_zero]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem local_zoom (W : WhiteNoise P F) (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z))
    (h : PredictableField F H) (hi : LocallySquareIntegrable P H)
    (j : PredictableField (changed F hT) G) (hj : LocallySquareIntegrable P G) (t : ℝ≥0) :
    ∀ᵐ w ∂P, localIntegral (noise W hT x) j hj t w =
      (factor T * c) * localIntegral W h hi (T*t) w := by
  have stage (n : ℕ) : ∀ᵐ w ∂P, (↑(T*t) : WithTop ℝ≥0) ≤ energyStop H n w →
      localIntegral (noise W hT x) j hj t w =
        (factor T * c) * localIntegral W h hi (T*t) w := by
    have hs := h.isStoppingTime_energyStop n
    have hm := h.memLp_energyStop (P:=P) n
    have ks := stopping hT hs
    have se := stop_zoom hT (energyStop H n) e
    have km := mem_zoom hT se hm
    have a := upTo_zoom W hT se (h.stopField hs) hm (j.stopField ks) km t
    filter_upwards [Gaussian.localIntegral_agrees_stop W h hi hs hm (T*t),
      Gaussian.localIntegral_agrees_stop (noise W hT x) j hj ks km t,
      Lp.coeFn_smul (factor T * c) (integralUpTo W (h.stopField hs) hm (T*t))] with w hw hjw he ht
    rw [hw ht,hjw ((le_scaledStop hT _ _ _).mpr ht),a,he]
    rfl
  filter_upwards [(hi.isLocalizingSequence h).tendsto_top,ae_all_iff.mpr stage] with w hw he
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top (T*t)))).exists
  exact he n hn.le

open Physical (powerIndex focus FM)

theorem test_walsh (W : WhiteNoise P F) (hT : 0 < T) (x : ℝ) {γ : ℝ} (hg : γ < 1)
    (u : Paths.Field Ω) : TestWalsh W hT x γ (powerIndex 2 γ) u := by
  intro f _ H G p l q j t
  have a := local_zoom W hT (spatial_integrand hT (powerIndex 2 γ) γ x f u) p l q j t
  rwa [coefficient hT hg _ rfl] at a

theorem white_solution {W : WhiteNoise P F} {γ : ℝ} {ν : FM} {X : Paths.Process Ω}
    {u : Paths.Field Ω} (hT : 0 < T) (x : ℝ) (sol : Gaussian.Solution W γ ν X u) :
    let k := powerIndex 2 γ
    Gaussian.Solution (noise W hT x) γ (focus T k x ν) (process T k x X) (field T k x u) :=
  white_solution_of_walsh hT x sol (test_walsh W hT x sol.admissible.2 u)

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.scaledStop
#print axioms Unified.Local17.Zoom.scaledStop
#check Unified.Local17.Zoom.le_scaledStop
#print axioms Unified.Local17.Zoom.le_scaledStop
#check Unified.Local17.Zoom.stopping
#print axioms Unified.Local17.Zoom.stopping
#check Unified.Local17.Zoom.stop_zoom
#print axioms Unified.Local17.Zoom.stop_zoom
#check Unified.Local17.Zoom.upTo_zoom
#print axioms Unified.Local17.Zoom.upTo_zoom
#check Unified.Local17.Zoom.local_zoom
#print axioms Unified.Local17.Zoom.local_zoom
#check Unified.Local17.Zoom.test_walsh
#print axioms Unified.Local17.Zoom.test_walsh
#check Unified.Local17.Zoom.white_solution
#print axioms Unified.Local17.Zoom.white_solution
