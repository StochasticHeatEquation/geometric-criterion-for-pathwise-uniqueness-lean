import Unified.Laplace30.MarkHorizon
import Unified.Laplace30.UntilLimit
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {η : ℝ}
    {X Y B G : ℝ × Ω × ℝ → ℝ} {hK : 0 < K}
    {J : ℝ → Ω → Prop}

local instance : SigmaFinite clockMeasure :=
  SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

def lineFeed (T ξ γ : ℝ) (A : Set ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ)
    (p : ℝ × ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  freeImpulse T s y p * coef T A ξ γ id f s ω y

omit m in
theorem bind_line (p : ℝ × ℝ) :
    bindRow (freeImpulse T) p (emit A ξ γ loc (frame T f)) =
      lineFeed T ξ γ A f p := by
  funext s ω y
  simp [bindRow,lineFeed,coef,response,emit,frame,loc,zeroExtendField]

theorem impulse_coords (hT : 0 < T) (p : ℝ × ℝ) :
    Measurable (fun z : ℝ × ℝ => freeImpulse T z.1 z.2 p) := by
  have h := (free_rows hT measurable_fst measurable_snd measurable_const
    (show MemLp (fun _ : ℝ × ℝ => (1:ℝ)) 2 (Measure.dirac (0,0)) from memLp_const 1)).1
  simpa only [Function.comp_def,mul_one] using h.comp
    (show Measurable (fun z : ℝ × ℝ => (z,p)) from measurable_id.prodMk measurable_const)

theorem feed_pred (hT : 0 < T) (ha : Convex ℝ A) (hf : PredictableField F f) (p : ℝ × ℝ) :
    PredictableField F (lineFeed T ξ γ A f p) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht := NNReal.continuous_coe.measurable.comp (Picard.predictable_time (F := F))
  exact ((impulse_coords hT p).comp ((ht.comp measurable_fst).prodMk measurable_snd)).mul
    (coef_pred ha measurable_id hf)

theorem feed_l2 (hT : 0 < T) (ha : Convex ℝ A) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hf : PredictableField F f) (hi : MemLp (frame T f) 2 (planeNoise P)) :
    ∀ᵐ p ∂volume, MemLp (plain (lineFeed T ξ γ A f p)) 2 (baseMeasure P) := by
  have hm := basic_meas (coef_pred (T:=T) (ξ:=ξ) (γ:=γ) ha measurable_id hf)
  have hj := coef_mem ha hξ hg hg' measurable_id hf hi
  have h := free_rows hT time_meas measurable_snd hm hj
  filter_upwards [h.2.prod_left_ae] with p hp
  exact (memLp_two_iff_integrable_sq
    (basic_meas (feed_pred hT ha hf p)).aestronglyMeasurable).mpr hp

end Unified.Laplace30.MarkedGrid
