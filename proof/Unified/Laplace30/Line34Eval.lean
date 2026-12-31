import Unified.Laplace30.Line34Terminal
import Unified.Laplace30.Line34Read

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}

variable {u : Paths.Field Ω} {X : Paths.Process Ω} {k : ℕ}

def tested (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (T : ℝ≥0)
    (φ : ℝ →ᵇ ℝ) (f : ScalarField Ω) : ScalarField Ω :=
  whiteWeight (lineTest T φ) (DC30.coef T b.A b.ξ γ id f)

omit m in
theorem tested_value (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (T : ℝ≥0)
    (φ : ℝ →ᵇ ℝ) (f : ScalarField Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    tested b γ T φ f t ω y = if (t:ℝ) ∈ Ioo 0 (T:ℝ) then
      lineTest T φ (t,y) * amp34 b γ f t ω y else 0 := by
  by_cases ht : (t:ℝ) ∈ Ioo 0 (T:ℝ)
  · simp [tested,whiteWeight,DC30.coef,window,response,amp34,ht]
  simp [tested,whiteWeight,DC30.coef,window,response,Couple.shifted,Set.indicator,ht]

omit m in
theorem tested_lim (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (T : ℝ≥0)
    (φ : ℝ →ᵇ ℝ) (f : ScalarField Ω) : limited T b.A (tested b γ T φ f) := by
  intro t ω y hq
  rw [tested_value]
  split
  · next h =>
    have ht : t ∈ Ioc 0 T := ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.le⟩
    rw [amp34_off b γ f t ω (fun hy => hq ⟨ht,hy⟩),mul_zero]
  rfl

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem tested_pred (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (T : ℝ≥0)
    (φ : ℝ →ᵇ ℝ) (p : PredictableField F f) : PredictableField F (tested b γ T φ f) :=
  white_pred (line_meas T φ) (coef_pred b.interval.convex measurable_id p)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem tested_square (b : Local16.Strong.Fixed δ.val) (ok : RootAux.Admissible δ.val γ)
    (φ : ℝ →ᵇ ℝ) (p : PredictableField F f) (i : Theory10.Square P T univ f) :
    testSquare P T b.A (vecTest (tested b γ T φ f)) := by
  have hm := vec_meas (H:=tested b γ T φ f) (tested_pred b γ T φ p)
  filter_upwards [i] with ω hw
  have hl : box T b.A ≤ box T univ := Measure.restrict_mono_set _
    (show Ioc 0 T ×ˢ b.A ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1,trivial⟩)
  refine ((hw.mono_measure hl).norm.const_mul (‖φ‖ * b.lip γ)).mono'
    (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards with q
  simp only [vecTest,tested_value]
  have hlip : 0 ≤ b.lip γ := mul_nonneg (gamma0 ok) (Real.rpow_nonneg b.pos.le _)
  split
  · rw [norm_mul,mul_assoc]
    exact mul_le_mul (line_bound T φ _) (Theory12.emit_bound b.pos (gamma0 ok) ok.sub.le
      b.A id (f q.1 ω) q.2) (norm_nonneg _) (norm_nonneg _)
  rw [norm_zero]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) hlip) (norm_nonneg _)

theorem physical_test (ok : RootAux.Admissible δ.val γ)
    (φ : ℝ →ᵇ ℝ) (p : PredictableField F (real34 u))
    (hI : Compensated D (timeMarkField 1 (SHEClosed.Actual.amplitude b.scheme γ u)
      (Mild.backward T T φ)) I) :
    Compensated D (markPart T b.A (Ioi 0) (vecTest (tested b γ T φ (real34 u)))) I := by
  apply hI.congr_field (part_pred b.interval.measurableSet measurableSet_Ioi
    (pred_test (tested_pred b γ T φ p)))
  have hz : ∀ᵐ q ∂Stable.intensity δ, q.1 ≠ T := by
    rw [ae_iff]
    simpa only [not_not] using Stable.time_fibre_null δ T
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with z hne
  rcases z with ⟨ω,t,y,r⟩
  change t ≠ T at hne
  simp only [timeMarkField,Mild.backward,Mild.onTime,Real.rpow_one,markPart,vecTest]
  by_cases ht : t ∈ Ioc 0 T
  · have ht' : (t:ℝ) ∈ Ioo 0 (T:ℝ) :=
      ⟨by exact_mod_cast ht.1,by exact_mod_cast (lt_of_le_of_ne ht.2 hne)⟩
    have hl : lineTest T φ (t,y) = Mild.heat φ ((T:ℝ)-t) y := by
      rw [lineTest,ite_eq_left ht'.2]
      exact HeatStart.kernel_scaling φ (sub_pos.mpr ht'.2) y
    rw [indicator_of_mem ht,← amp34_real b ok u]
    by_cases hy : y ∈ b.A
    · by_cases hr : 0 < r
      · have hmem : (t,y,r) ∈ Ioc 0 T ×ˢ b.A ×ˢ Ioi (0:ℝ) := ⟨ht,hy,hr⟩
        rw [indicator_of_mem hmem,tested_value,ite_eq_left ht',hl,max_eq_left hr.le,mul_comm _ r]
      simp [Set.indicator,hr,max_eq_right (le_of_not_gt hr)]
    simp [Set.indicator,hy,amp34_off b γ (real34 u) t ω hy]
  simp [Set.indicator,ht]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem weight_truncated (D : MarkedPRM δ P F) (C : Strip) (hm : 0 < M)
    {w : ℝ × ℝ → ℝ} {l : ℝ} (mw : Measurable w) (hw : ∀ q, ‖w q‖ ≤ l)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P)) :
    ∃ (pw : PredictableField F (whiteWeight w f))
      (iw : MemLp (plain (whiteWeight w f)) 2 (baseMeasure P)),
      truncatedValue D C hm pw iw = compensated D hm (DC30.strip_le C) mw hw p i := by
  have iw : MemLp (plain (whiteWeight w f)) 2 (baseMeasure P) :=
    weight_L2 mw hw (q:=fun z : (Ω × ℝ≥0) × ℝ => ((z.1.2:ℝ),z.2)) (by fun_prop) i
  refine ⟨white_pred mw p,iw,?_⟩
  unfold truncatedValue compensated markTestIntegral
  congr 1
  apply D.integral_congr
  filter_upwards with z
  exact mul_assoc _ _ _

end Unified.Laplace30.DualOrder.Line34
end
