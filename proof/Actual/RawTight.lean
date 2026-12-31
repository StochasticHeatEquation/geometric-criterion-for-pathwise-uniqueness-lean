import Actual.L1Tight
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace

def cellK (a : ℝ) (C : ℝ≥0∞) (i : ℕ) (c : Node) :=
  25 * ENNReal.ofReal (a/(a-1)) * (C * volume (tile i c))^(1/a)

theorem cell_finite (i : ℕ) (c : Node) : volume (tile i c) ≠ ∞ := by
  rw [tile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem le_plane' (U : ℝ≥0) : Clock.spaceTime U ≤ (volume : Measure Plane) := by
  rw [on_strip]
  exact Measure.restrict_le_self

theorem cell_moment [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (D : MarkedPRM δ P F) (L : Layer δ k) {C : ℝ≥0∞}
    (ha : 1 < a) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C)
    (i : ℕ) {c : Node} (hf : 2 ≤ c.1) :
    (∫⁻ ω, ‖raw D L ω (address i c)‖ₑ ∂P) ≤ cellK a C i c := by
  let g : Ω × Point → ℝ := Limit.atom (weight L) i c (fun _ => 1)
  let U := stop i c
  have he (ω : Ω) : raw D L ω (address i c) = D.value g U ω := by
    rw [Limit.raw,coordinate_at _ _ hf]
    exact congrFun (cell_value D L hf (le_refl U)).symm ω
  have hw : SimpleWindow δ F g := cell_window L hf i
  have hm : Measurable (fun ω => ‖raw D L ω (address i c)‖ₑ) :=
    ((measurable_pi_apply _).comp (raw_meas D L)).eNorm
  have ht (l : ℝ) (hl : 0 < l) :
      P {ω | ENNReal.ofReal l < ‖raw D L ω (address i c)‖ₑ} ≤
        25 * ∫⁻ _ : Ω, min 1 ((C * volume (tile i c)) / ENNReal.ofReal (l^a)) ∂P := by
    refine le_trans (measure_mono ?_) (((simple_comp D hw).isIntegral.tail hw.pred U hl).trans
      (mul_le_mul_right (lintegral_mono ?_) _))
    · intro ω hω
      change ENNReal.ofReal l < ‖raw D L ω (address i c)‖ₑ at hω
      rw [he,Real.eNorm_eq_ofReal_abs] at hω
      exact ⟨U,le_rfl,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).mp hω⟩
    · intro ω
      refine min_le_min le_rfl ?_
      let f := fun _ : Ω => (tile i c).indicator (fun _ => (1:ℝ))
      have ha' := zero_lt_one.trans ha
      have hb := dominated_spent L hc hs ha' (f:=f) (g:=g) ω
        (measurable_const.indicator (tile_meas i c)) (fun _ => le_rfl) hl U
      have heq : (∫⁻ z, ‖f ω z‖ₑ^a ∂Clock.spaceTime U) = Clock.spaceTime U (tile i c) := by
        rw [← one_mul ((Clock.spaceTime U) _),← lintegral_indicator_const (tile_meas i c) 1]
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ tile i c <;> simp [f,hz,ENNReal.zero_rpow_of_pos ha']
      rw [heq,ENNReal.div_eq_inv_mul,mul_left_comm] at hb
      rw [ENNReal.div_eq_inv_mul]
      exact hb.trans (mul_le_mul_right (mul_le_mul_right (le_plane' U (tile i c)) _) _)
  have hh := clock_tail_moment P hm (measurable_const (a:=C * volume (tile i c))) zero_lt_one ha
    (C:=25) (by norm_num) ht
  simpa only [ENNReal.rpow_one,lintegral_const,measure_univ,mul_one,cellK] using hh

open Driven PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Vn" => (fun n => stage (D n) (L n) μ b (hp n) h.range)

theorem tight_raw (ha : 1 < a) (hc : C ≠ ∞) (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    TightRV Pn (fun n => raw (D n) (L n)) := by
  apply tight_countable
  intro q
  have hm (n) := ((measurable_pi_apply q).comp (raw_meas (D n) (L n))).eNorm.aemeasurable (μ:=Pn n)
  by_cases hu : ∃ (i : ℕ) (c : Node), 2 ≤ c.1 ∧ Encodable.decode q = some (i,c)
  · obtain ⟨i,c,hf,hq⟩ := hu
    have ha' := zero_lt_one.trans ha
    have hb : cellK a C i c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top hc (cell_finite _ _)))
    refine tight_of_moment hb hm (fun n => ?_)
    have he (ω : Ωn n) : raw (D n) (L n) ω q = raw (D n) (L n) ω (address i c) := by
      simp only [Limit.raw,coordinates,hq,address,Encodable.encodek]
    simp_rw [he]
    exact cell_moment (D n) (L n) ha hc (hs n) i hf
  have he (n) (ω : Ωn n) : raw (D n) (L n) ω q = 0 := by
    unfold Limit.raw coordinates
    cases hq : Encodable.decode (α:=ℕ × Node) q with
    | none => rfl
    | some z =>
      have hz : ¬2 ≤ z.2.1 := fun hh => hu ⟨z.1,z.2,hh,hq⟩
      simp [hz]
  exact tight_of_moment ENNReal.zero_ne_top hm (fun n => by simp [he])

theorem joint_tight (hj : ∀ n, 2 ≤ j n) (hc : C ≠ ∞)
    (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    TightRV Pn (fun n => pairAt (D n) (L n) μ b (hp n) h.range) :=
  (tight_E D L μ b hp h hj hc hs).pair (tight_raw D L h.lower hc hs)

end SHEClosed.Actual.Tight
