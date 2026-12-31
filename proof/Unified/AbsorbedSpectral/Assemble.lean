import Unified.AbsorbedSpectral.Sequence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open Unified.Local19
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

variable {i : Option Stable.Index} {γ : ℝ} {r : ℝ≥0} {f : AbsorptionSign.Test}
  (sf : HasCompactSupport (⇑f)) (hf : ∀ x, 0 ≤ f x)
variable {p : ℕ → Ready.{v} i γ r} {x : ∀ n, (p n).w.Ω → Slice}
variable {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
variable {δ : ℕ → ℝ≥0} (hd : ∀ n, 0 < δ n)

theorem shortLimitData_of_spectral {Φ : FM → ℝ} {b : ℕ → ℝ}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (rec : ∀ n, CutRecord (p n) (x n) (Q n)) (lim : Tendsto Q atTop (𝓝 R))
    (hδ : Tendsto (fun n => (δ n:ℝ)) atTop (𝓝[>] (0:ℝ)))
    (hδ' : ∀ n, (δ n:ℝ) ≤ 1/2)
    (hsp : ∀ e : ℝ, 0 < e → vanishes (sequenceLaw sf hf (p:=p) hd)
      (errorBad Φ (fun n => (p n).terminal (δ n) 0) (fun n => (p n).terminal (δ n) 1) b e)) :
    ShortLimitData (sequenceLaw sf hf (p:=p) hd) Q x
      (fun n => (p n).terminal (δ n) 0) (fun n => (p n).terminal (δ n) 1) Φ γ f b := by
  refine ⟨fun n => (rec n).past.mono ((p n).w.F.le _) le_rfl,
    family_changed_law sf hf hd rec,
    family_levels sf hf hd rec,?_,?_,family_tail_tight sf hf hd hg rec lim hδ',hsp⟩
  · intro j
    change vanishes _ (fun n => {w | 1/((j.2:ℝ)+1) <
      |Theory06.Vague.code ((p n).terminal (δ n) 0 w : Measure ℝ) j.1 -
        transformedCode γ f (profileOf (x n w) 0) j.1|})
    exact family_test_small sf hf hd hg rec lim hδ j.1 0 (1/((j.2:ℝ)+1)) (by positivity)
  · intro j
    change vanishes _ (fun n => {w | 1/((j.2:ℝ)+1) <
      |Theory06.Vague.code ((p n).terminal (δ n) 1 w : Measure ℝ) j.1 -
        transformedCode γ f (profileOf (x n w) 1) j.1|})
    exact family_test_small sf hf hd hg rec lim hδ j.1 1 (1/((j.2:ℝ)+1)) (by positivity)

section Original

variable {r1 : ℝ≥0}

def scaledReady (w : RawPair.{v} i γ) (hr : r ∈ Ioo (0:ℝ≥0) 1) :
    Ready.{v} i γ (r/(1-r)) :=
  Ready.prepare (w.scaled (tsub_pos_of_lt hr.2)) (div_pos hr.1 (tsub_pos_of_lt hr.2))

theorem scaledReady_cut_record (w : RawPair.{v} i γ) (hr : r ∈ Ioo (0:ℝ≥0) 1)
    {Q : ProbabilityMeasure Slice} {x : w.Ω → Slice}
    (mx : Measurable[w.F r] x) (map : w.P.map x = (Q : Measure Slice))
    (he : ∀ᵐ a ∂w.P,
      Theory06.Vague.density (read (x a).1.1) = (zoomed (powerIndex (orderedAlpha i) γ) (r:ℝ) w.X a : Measure ℝ) ∧
      Theory06.Vague.density (read (x a).1.2) = (zoomed (powerIndex (orderedAlpha i) γ) (r:ℝ) w.U a : Measure ℝ) ∧
      (x a).2.1 = moment (zoomed (powerIndex (orderedAlpha i) γ) (r:ℝ) w.X a) 128 ∧
      (x a).2.2 = moment (zoomed (powerIndex (orderedAlpha i) γ) (r:ℝ) w.U a) 128) :
    CutRecord (scaledReady w hr) x Q := by
  refine ⟨?_,map,?_⟩
  · change Measurable[w.F ((1-r)*(r/(1-r)))] x
    rwa [mul_div_cancel₀ _ (tsub_pos_of_lt hr.2).ne']
  · intro j
    filter_upwards [he] with a h
    fin_cases j
    · change _ = (Zoom.process (1-r) _ 0 w.X (r/(1-r)) a : Measure ℝ) ∧
        _ = moment (Zoom.process (1-r) _ 0 w.X (r/(1-r)) a) 128
      rw [cut_zoom_eq w.X _ r hr.2 a]
      exact ⟨h.1,h.2.2.1⟩
    · change _ = (Zoom.process (1-r) _ 0 w.U (r/(1-r)) a : Measure ℝ) ∧
        _ = moment (Zoom.process (1-r) _ 0 w.U (r/(1-r)) a) 128
      rw [cut_zoom_eq w.U _ r hr.2 a]
      exact ⟨h.2.1,h.2.2.2⟩

theorem scaledReady_terminal (w : RawPair.{v} i γ) (hr : r ∈ Ioo (0:ℝ≥0) 1)
    {δ : ℝ≥0} (hd : δ < 1) (a : w.Ω) (j : Fin 2) :
    (scaledReady w hr).terminal δ j a =
      zoomed (powerIndex (orderedAlpha i) γ) ((r+(1-r)*δ:ℝ≥0):ℝ)
        (pairVec w.X w.U j) a := by
  fin_cases j
  · exact terminal_zoom_eq w.X _ r hr.2 δ hd a
  · exact terminal_zoom_eq w.U _ r hr.2 δ hd a

def shortDuration (r r1 : ℝ≥0) (j : ℕ) : ℝ≥0 :=
  min (1/2) ((r1-r)/(1-r)) / ((j:ℝ≥0)+1)

theorem shortDuration_pos (hr : r < r1) (hr1 : r1 < 1) (j : ℕ) :
    0 < shortDuration r r1 j := by
  unfold shortDuration
  exact div_pos (lt_min (by norm_num) (div_pos (tsub_pos_of_lt hr)
    (tsub_pos_of_lt (hr.trans hr1)))) (by positivity)

theorem shortDuration_le_half (r r1 : ℝ≥0) (j : ℕ) :
    shortDuration r r1 j ≤ 1/2 := by
  unfold shortDuration
  exact (div_le_self bot_le (by norm_num : (1:ℝ≥0) ≤ (j:ℝ≥0)+1)).trans (min_le_left _ _)

theorem shortDuration_time (hr : r < r1) (hr1 : r1 < 1) (j : ℕ) :
    r + (1-r)*shortDuration r r1 j ∈ Icc r r1 := by
  have hp : 0 < 1-r := tsub_pos_of_lt (hr.trans hr1)
  have h : shortDuration r r1 j ≤ (r1-r)/(1-r) :=
    (div_le_self bot_le (by norm_num : (1:ℝ≥0) ≤ (j:ℝ≥0)+1)).trans (min_le_right _ _)
  refine ⟨le_self_add,?_⟩
  have hs := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_div_cancel₀ _ hp.ne'] at hs
  exact (add_le_add (le_refl r) hs).trans_eq (show r+(r1-r)=r1 from (add_comm _ _).trans (tsub_add_cancel_of_le hr.le))

theorem shortDuration_zero (r r1 : ℝ≥0) :
    Tendsto (fun j => (shortDuration r r1 j : ℝ)) atTop (𝓝 0) := by
  simp only [shortDuration,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
    ((min (1/2) ((r1-r)/(1-r)) : ℝ≥0):ℝ)).congr (fun j => by ring)

end Original

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.shortLimitData_of_spectral
#print axioms Unified.AbsorbedSpectral.scaledReady_cut_record
#print axioms Unified.AbsorbedSpectral.shortDuration_zero
