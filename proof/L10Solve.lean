import TriHeatFinite

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open Group02.RegDensity ClockRoot
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
noncomputable section
namespace SHEUnified.TriHeat.JumpBand
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {M ε : ℝ}
    {S : ℝ≥0} {k : ℕ} {f g c : ScalarField Ω} {η K : ℝ} {ν : FiniteMeasure ℝ}
    {H : Input Ω} {J : ℝ≥0 → Ω → Conv.Space}

def up (f : ScalarField Ω) : ScalarField Ω := fun t ω y => max (f t ω y) 0
def down (f : ScalarField Ω) : ScalarField Ω := fun t ω y => max (-f t ω y) 0

theorem pred_up (hf : PredictableField F f) : PredictableField F (up f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.max hf measurable_const

theorem pred_down (hf : PredictableField F f) : PredictableField F (down f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.max (Measurable.neg hf) measurable_const

theorem prod_pred (hc : PredictableField F c) (hf : PredictableField F f) :
    PredictableField F (c*f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.mul hc hf

theorem prod_weight (hc : Multiplier F (active k) c K) (hf : Weighted P F S η f) :
    Weighted P F S η (c*f) := by
  have hp := prod_pred hc.pred hf.1
  refine ⟨hp,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2)
    (norm_le_of_field (l:=K) hp hf.1 ?_)⟩
  intro t ω y
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc.bound _ _ _) (norm_nonneg _)

theorem wt_up (hf : Weighted P F S η f) : Weighted P F S η (up f) := by
  refine ⟨pred_up hf.1, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2)
    (norm_le_of_field (l:=1) (pred_up hf.1) hf.1 ?_)⟩
  intro t ω y
  simpa [up,Real.norm_eq_abs] using abs_max_sub_max_le_abs (f t ω y) 0 0

theorem wt_larger (hf : Weighted P F S η f) {b : ℝ} (hb : η ≤ b) :
    Weighted P F S b f := by
  refine ⟨hf.1,ne_top_of_le_ne_top hf.2 ?_⟩
  unfold normη
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono
  intro ω
  dsimp only
  rw [cost_eq,cost_eq]
  apply lintegral_mono_ae
  filter_upwards [strip_time S] with z hz
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hb) hz.1.le))) _

def lin (B : Integral P F S) (d : ℝ) (g : ScalarField Ω) :=
  LinearInputs16.K B freeRows (scalar Ω 1) (scalar Ω d) g

def step (B : Integral P F S) (ν : FiniteMeasure ℝ) (d : ℝ) (c f : ScalarField Ω) :=
  heat Ω ν + lin B d (c*f)

variable {B : Integral P F S} {d : ℝ}
theorem lin_bound (ha : ScalarAdapted B) (hη : 0 < η) (hf : Weighted P F S η f) (d : ℝ) :
    Weighted P F S η (lin B d f) ∧
      normη P S η (lin B d f) ≤ ENNReal.ofReal (lipRate B d η) * normη P S η f := by
  have hs := linear_mild_inputs B ha freeRows (scalar_mul F 1) (scalar_mul F d) (hf.field hη)
  have h := hs.2.2 η hη (energy_fin hf.2)
  exact ⟨⟨hs.1.pred,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2) h⟩,h⟩

theorem step_weight (ha : ScalarAdapted B) (hη : 0 < η)
    (hc : Multiplier F (active k) c K) (hf : Weighted P F S η f) :
    Weighted P F S η (step B ν d c f) :=
  (heat_weighted ν hη).add (lin_bound ha hη (prod_weight hc hf) d).1

theorem step_bound (ha : ScalarAdapted B) (hη : 0 < η)
    (hc : Multiplier F (active k) c K) (hf : Weighted P F S η f) (hg : Weighted P F S η g) :
    normη P S η (step B ν d c f - step B ν d c g) ≤
      ENNReal.ofReal (lipRate B d η * K) * normη P S η (f-g) := by
  have h1 := prod_weight hc hf
  have h2 := prod_weight hc hg
  have hs := K_sub_ae B ha freeRows (scalar_mul F 1) (scalar_mul F d)
    (h1.field hη) (h2.field hη)
  rw [step,step,add_sub_add_left_eq_sub,lin,lin,← norm_congr hs,
    ENNReal.ofReal_mul (lipRate_nn B d hη),mul_assoc]
  refine (lin_bound ha hη (h1.sub h2) d).2.trans (mul_le_mul_right ?_ _)
  rw [← mul_sub]
  apply norm_le_of_field (prod_pred hc.pred (hf.sub hg).1) (hf.sub hg).1
  intro t ω y
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc.bound _ _ _) (norm_nonneg _)

theorem up_diff (hf : PredictableField F f) (hg : PredictableField F g) :
    normη P S η (up f - up g) ≤ normη P S η (f-g) := by
  suffices normη P S η (up f - up g) ≤ ENNReal.ofReal 1 * normη P S η (f-g) by simpa
  refine norm_le_of_field (pred_sub (pred_up hf) (pred_up hg)) (pred_sub hf hg) ?_
  intro t ω y
  simpa [up,Real.norm_eq_abs] using abs_max_sub_max_le_abs (f t ω y) (g t ω y) 0

theorem clipped_solution (ha : ScalarAdapted B) (hη : 0 < η)
    (hc : Multiplier F (active k) c K) (hl : lipRate B d η * K < 1)
    (ν : FiniteMeasure ℝ) :
    ∃ f, Weighted P F S η f ∧ EqualOn P S f (step B ν d c (up f)) := by
  exact predictable_fixed (P:=P) (F:=F) (S:=S) (η:=η)
    (fun f => step B ν d c (up f)) (fun _ hf => step_weight ha hη hc (wt_up hf))
    _ (Real.toNNReal_lt_one.mpr hl) (fun f g hf hg =>
      (step_bound (ν:=ν) (d:=d) ha hη hc (wt_up hf) (wt_up hg)).trans
        (mul_le_mul_right (up_diff hf.1 hg.1) _))

theorem step_read (ha : ScalarAdapted B) (hη : 0 < η)
    (hc : Multiplier F (active k) c K) (hf : Weighted P F S η f) :
    ∀ᵐ ω ∂P, slice (step B ν d c f) ω =ᵐ[Clock.spaceTime S]
      mildValue S ν d (c*f) (B.vector (input S (c*f))) ω := by
  filter_upwards [(maps B ha freeRows (scalar_mul F 1) (scalar_mul F d)
    ((prod_weight hc hf).field hη)).2] with ω h
  exact (heat_eq S ν ω).add h

end SHEUnified.TriHeat.JumpBand
end
