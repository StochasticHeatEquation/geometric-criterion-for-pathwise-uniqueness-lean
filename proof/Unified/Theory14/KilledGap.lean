import Unified.Theory14.KilledPartition

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

variable (R : ℝ) (f : Profile) (w : List Tag)

def liveState (t : ℝ≥0) : Profile :=
  if 0 < t ∧ (t : WithTop ℝ≥0) ≤ crossing (drift L) R f w then
    state (drift L) R f w t else 0

def speed (i : ℤ) (r : ℝ) := rawDrift L (liveState L R f w r.toNNReal) i

theorem raw_zero (i : ℤ) : rawDrift L 0 i = 0 := by
  simp [rawDrift,Real.zero_rpow (zero_lt_one.trans L.hα).ne']

variable {s t : ℝ≥0}

theorem translate_integral (hst : s ≤ t) (x : Profile) (hx : Nonneg D x)
    (i : ℤ) (hi : i ∈ D) :
    move L (t-s) x i = x i + ∫ r in (s : ℝ)..(t : ℝ),
      rawDrift L (move L (r-s).toNNReal x) i := by
  let g (u : ℝ) := rawDrift L (move L u.toNNReal x) i
  have h := coordinate L (t-s) x hx i hi
  have hc : Continuous (fun u => rawDrift L (move L u x) i) := (raw_cont L i).comp (move_cont L x)
  rw [dt,integral_map measurable_real_toNNReal.aemeasurable hc.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le (t-s).coe_nonneg, NNReal.coe_sub hst] at h
  rw [intervalIntegral.integral_comp_sub_right g (s : ℝ),sub_self]
  exact h

theorem restart (a : Memory) (ha : a.1 ≤ s) (hst : s ≤ t) :
    Candidates.evolve (drift L) a t =
      move L (t-s) (Candidates.evolve (drift L) a s) := by
  change move L (t-a.1) a.2 = move L (t-s) (move L (s-a.1) a.2)
  rw [← move_add,add_comm,tsub_add_tsub_cancel hst ha]

/-- Open gap integration. The endpoint is the pre-jump state at t.
When the level was already crossed at s, the stopped drift is zero. -/
theorem gap (hw : Ordered w) (hst : s < t) (h : Between w s t)
    (i : ℤ) (hi : i ∈ D) : Increment (speed L R f w i) s t
      (state (drift L) R f w s i) (left (drift L) R f w t i) := by
  let G := drift L
  let a := run G R (initial f) (through s w)
  have ha : a.1 ≤ s := stamp_bound G R (a := initial f) zero_le
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have hm (r : ℝ) (hr : r ∈ Ioo (s : ℝ) (t : ℝ)) : r.toNNReal ∈ Ioo s t := by
    have h0 := s.coe_nonneg.trans hr.1.le
    exact ⟨NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal r h0]; exact hr.1),
      NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal r h0]; exact hr.2)⟩
  have he : left G R f w t = value G R t a := by rw [left,h.prefix hst]
  change Increment _ s t (value G R s a i) (left G R f w t i)
  rw [he]
  by_cases hb : mass L a.2 < R
  · let x := Candidates.evolve G a s
    have hx : Nonneg D x := move_pos L _ _
    refine Increment.from_cont (k := fun r => rawDrift L (move L (r-s).toNNReal x) i)
      hst.le (((raw_cont L i).comp (move_cont L x)).comp
        (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))) ?_ ?_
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
      rw [speed,liveState,ite_eq_left (And.intro (lt_of_le_of_lt zero_le hr'.1) ht.le),
        state,h.fixed hr']
      change rawDrift L (value G R _ a) _ = _
      rw [value,ite_eq_left hb,restart L a ha hr'.1.le,hs]
    · rw [value,value,ite_eq_left hb,ite_eq_left hb,restart L a ha hst.le]
      exact translate_integral L hst.le x hx i hi
  · have ht := (crossing_le G R f hw s).mpr (le_of_not_gt hb)
    refine Increment.from_cont (k := fun _ => 0) hst.le continuous_const ?_ ?_
    · intro r hr
      have hn := (lt_of_le_of_lt ht (WithTop.coe_lt_coe.mpr (hm r hr).1)).not_ge
      rw [speed,liveState,ite_eq_right (fun z => hn z.2),raw_zero]
    · simp [value,hb]
end Unified.Theory14.Killed
