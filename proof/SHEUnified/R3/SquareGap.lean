import SHEUnified.R3.SquareFlow

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

/-- Additive inequality for the discounted mass minus the realized jump sum. -/
def SquareStep (g : ℝ → ℝ) (s t : ℝ≥0) (x y : ℝ) : Prop :=
  IntervalIntegrable g volume (s : ℝ) (t : ℝ) ∧
    y + (∫ r in (s : ℝ)..(t : ℝ), g r) ≤ x

variable {g k : ℝ → ℝ} {s t u : ℝ≥0} {x y z : ℝ}

theorem square_join (a : SquareStep g s u x y) (b : SquareStep g u t y z) :
    SquareStep g s t x z := by
  refine ⟨a.1.trans b.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals a.1 b.1]
  linarith only [a.2,b.2]

theorem square_cont (hst : s ≤ t) (hk : Continuous k)
    (he : ∀ r ∈ Ioo (s : ℝ) (t : ℝ), g r = k r)
    (hy : y + (∫ r in (s : ℝ)..(t : ℝ), k r) ≤ x) : SquareStep g s t x y := by
  have h := Killed.Increment.from_cont (g := g) (x := 0)
    (y := ∫ r in (s : ℝ)..(t : ℝ), k r) hst hk he (zero_add _).symm
  refine ⟨h.1,?_⟩
  have e := h.2
  rw [zero_add] at e
  rwa [← e]

variable {D : Finset ℤ} (L : Model D) (R : ℝ) (f : Profile) (w : List Tag)

def squareGapCharge (r : ℝ) : ℝ :=
  let a := r.toNNReal
  discount L a * squareCharge L
    (if 0 < a ∧ (a : WithTop ℝ≥0) ≤ crossing (Killed.drift L) R f w then
      left (Killed.drift L) R f w a else 0)

theorem charge_zero : squareCharge L 0 = 0 := by
  simp [squareCharge,totalRate,siteRate,Real.zero_rpow (zero_lt_one.trans L.hα).ne']

theorem discount_antitone : Antitone (discount L) := by
  intro a b hab
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr (cost_nonneg _)))

/-- On an open gap, the right end of the estimate is evaluated before
its candidate. After a crossing the charge is zero, but the discount
continues to decrease even if the crossing mark was very large. -/
theorem square_gap (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (hw : Ordered w) (hst : s < t) (h : Killed.Between w s t) :
    SquareStep (squareGapCharge L R f w) s t
      (discount L s * mass L (state (Killed.drift L) R f w s) ^ 2)
      (discount L t * mass L (left (Killed.drift L) R f w t) ^ 2) := by
  let G := Killed.drift L
  let a := run G R (initial f) (through s w)
  have ha : a.1 ≤ s := stamp_bound G R (a := initial f) zero_le
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have hm (r : ℝ) (hr : r ∈ Ioo (s : ℝ) (t : ℝ)) : r.toNNReal ∈ Ioo s t := by
    have h0 := s.coe_nonneg.trans hr.1.le
    exact ⟨NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal r h0]; exact hr.1),
      NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal r h0]; exact hr.2)⟩
  have he : left G R f w t = value G R t a := by rw [left,h.prefix hst]
  change SquareStep _ s t (discount L s * mass L (value G R s a) ^ 2)
      (discount L t * mass L (left G R f w t) ^ 2)
  rw [he]
  by_cases hb : mass L a.2 < R
  · let v := Candidates.evolve G a s
    have hv : Nonneg D v := Killed.move_pos L _ _
    refine square_cont (k := fun r => discount L r *
      squareCharge L (Killed.move L (r-s).toNNReal v)) hst.le ?_ ?_ ?_
    · exact (discount_continuous L).mul (((charge_continuous L).comp
        (Killed.move_cont L v)).comp (continuous_real_toNNReal.comp
          (continuous_id.sub continuous_const)))
    · intro r hr
      have hr' := hm r hr
      have ht : (r.toNNReal : WithTop ℝ≥0) < crossing G R f w := by
        apply lt_of_not_ge
        rw [crossing_le G R f hw,h.fixed hr']
        exact hb.not_ge
      have h0 := s.coe_nonneg.trans hr.1.le
      have hs : r.toNNReal - s = (r-s).toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_sub hr'.1.le,Real.coe_toNNReal r h0,
          Real.coe_toNNReal _ (sub_nonneg.mpr hr.1.le)]
      have hp : prior r.toNNReal w = through s w :=
        Killed.Between.prefix (w := w) (fun p hp hz => h p hp ⟨hz.1,hz.2.trans hr'.2⟩) hr'.1
      dsimp only [squareGapCharge]
      rw [Real.coe_toNNReal r h0,ite_eq_left (And.intro
        (lt_of_le_of_lt zero_le hr'.1) ht.le),left,hp]
      change discount L r * squareCharge L (value G R r.toNNReal a) = _
      rw [value,ite_eq_left hb,Killed.restart L a ha hr'.1.le,hs]
    · rw [value,value,ite_eq_left hb,ite_eq_left hb,Killed.restart L a ha hst.le]
      exact square_flow L hα hκ hst.le v hv
  · have ht := (crossing_le G R f hw s).mpr (le_of_not_gt hb)
    refine square_cont (k := fun _ => 0) hst.le continuous_const ?_ ?_
    · intro r hr
      have hn := (lt_of_le_of_lt ht (WithTop.coe_lt_coe.mpr (hm r hr).1)).not_ge
      have hn' : ¬ (0 < r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ crossing G R f w) :=
        fun h' => hn h'.2
      dsimp only [squareGapCharge]
      rw [ite_eq_right hn',charge_zero,mul_zero]
    · simp only [value,ite_eq_right hb,intervalIntegral.integral_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (discount_antitone L (NNReal.coe_le_coe.mpr hst.le))
        (sq_nonneg _)

end SHEUnified.R3
