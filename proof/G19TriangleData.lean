import G19TriangularLaw
import G19DRecovery

open MeasureTheory Set Filter Unified
open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {x : Ω → Space × Space} {u v : Paths.Field Ω}

structure Realizes (P : Measure Ω) (F : Filtration ℝ≥0 m) (x : Ω → Space × Space)
    (u v : Paths.Field Ω) : Prop where
  pu : Paths.PredictableField F.predictable u
  pv : Paths.PredictableField F.predictable v
  xu : represents P read (Prod.fst ∘ x) u
  xv : represents P read (Prod.snd ∘ x) v

/-- Equality of strong path coordinates follows from the two representations,
on the same full-measure set for every integer slab and both norms. -/
theorem represented_path {Y : Ω → Space}
    (hv : Paths.PredictableField F.predictable v)
    (hy : represents P read Y v) : Y =ᵐ[P] path v := by
  have h := limit_rep hv (represented_local coords hy hv)
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => represent_box coords hy hv n),
    ae_all_iff.mpr (fun n : ℕ => represent_box coords h hv n)] with w a b
  apply Subtype.ext
  funext n
  have e : value (read (Y w)) =ᵐ[Clock.spaceTime n] value (read (path v w)) := by
    filter_upwards [a n,b n] with z hz hz'
    exact congrArg (fun u : ℝ≥0 => (u:ℝ)) (hz.trans hz'.symm)
  exact Prod.ext
    (Lp.ext ((SHEClosed.Actual.PathSpace.first (Y w) n).trans
      (e.trans (SHEClosed.Actual.PathSpace.first (path v w) n).symm)))
    (Lp.ext ((SHEClosed.Actual.PathSpace.next (Y w) n).trans
      (e.trans (SHEClosed.Actual.PathSpace.next (path v w) n).symm)))

namespace Range
variable (r : Range)

theorem actual_nonneg (k : ℕ) (y u v : ℝ) : 0 ≤ r.actual k y u v := by
  let a := min (max u 0) (k:ℝ)
  let b := min (max v 0) (k:ℝ)
  have ha : 0 ≤ a := le_min (le_max_right _ _) (Nat.cast_nonneg _)
  have hb : 0 ≤ b := le_min (le_max_right _ _) (Nat.cast_nonneg _)
  have hd := sub_nonneg.mpr (Real.rpow_le_rpow ha (le_add_of_nonneg_right hb)
    (zero_le_one.trans r.hj))
  unfold actual
  dsimp only
  split
  · exact sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_left hd) r.inv_pos'.le)
  · exact le_rfl

def stageField (k : ℕ) (u v : Paths.Field Ω) : Paths.Field Ω :=
  fun s w y => (r.actual k y (u s w y) (v s w y)).toNNReal

theorem stage_eq (k : ℕ) (s : ℝ≥0) (w : Ω) (y : ℝ) :
    (r.stageField k u v s w y : ℝ) = r.actual k y (u s w y) (v s w y) :=
  Real.coe_toNNReal _ (r.actual_nonneg ..)

theorem stage_pred (k : ℕ) (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) :
    Paths.PredictableField F.predictable (r.stageField k u v) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have mu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := pu
  have mv : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := pv
  have a := NNReal.continuous_coe.measurable.comp mu
  have b := NNReal.continuous_coe.measurable.comp mv
  unfold Paths.PredictableField stageField actual
  dsimp only
  apply Measurable.real_toNNReal
  refine Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const) ?_ measurable_const
  have x := (a.max (measurable_const (a:=(0:ℝ)))).min (measurable_const (a:=(k:ℝ)))
  have y := (b.max (measurable_const (a:=(0:ℝ)))).min (measurable_const (a:=(k:ℝ)))
  exact (((((x.add y).pow_const r.j).sub (x.pow_const r.j)).add
    measurable_const).pow_const r.α⁻¹).sub measurable_const

def finalField (u v : Paths.Field Ω) : Paths.Field Ω :=
  fun s w y => rootAmp r.α r.j (u s w y) (v s w y)

theorem stage_rep (h : Realizes P F x u v) (n k : ℕ) :
    ∀ᵐ w ∂P, ⇑(r.truncated n k (x w)) =ᵐ[Clock.spaceTime n]
      fun z => (r.stageField k u v z.1.toNNReal w z.2 : ℝ) := by
  simpa only [stage_eq] using r.actual_pre (x:=x) n k h.pu h.pv h.xu h.xv

theorem final_rep (h : Realizes P F x u v) (n : ℕ) :
    ∀ᵐ w ∂P, ⇑(r.amplitude n (x w)) =ᵐ[Clock.spaceTime n]
      fun z => (r.finalField u v z.1.toNNReal w z.2 : ℝ) :=
  r.actual_limit (x:=x) n h.pu h.pv h.xu h.xv

theorem inputs {a : Paths.Field Ω} (pa : Paths.PredictableField F.predictable a)
    (f : ∀ n, Ω → r.V n)
    (h : ∀ n, ∀ᵐ w ∂P, ⇑(f n w) =ᵐ[Clock.spaceTime n]
      fun z => (a z.1.toNNReal w z.2 : ℝ)) :
    Inputs P F r.α 1 a := by
  refine ⟨zero_le_one,pa,?_⟩
  filter_upwards [ae_all_iff.mpr h] with w hw T
  obtain ⟨n,hn⟩ := exists_nat_ge (T:ℝ)
  have hm : Clock.spaceTime T ≤ Clock.spaceTime n := sub_strip hn
  have ha := zero_lt_one.trans r.ha
  have hl := ((Lp.memLp (f n w)).ae_eq (hw n)).mono_measure hm
  have b := (memLp_iff_lintegral_rpow_eNorm_lt_top (p:=r.out)
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top hl.aestronglyMeasurable).mp hl
  simpa only [out,Clock.power,mul_one,ENNReal.toReal_ofReal ha.le,Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] using b

theorem stage_inputs (h : Realizes P F x u v) (k : ℕ) :
    Inputs P F r.α 1 (r.stageField k u v) :=
  r.inputs (r.stage_pred k h.pu h.pv) (fun n w => r.truncated n k (x w))
    (fun n => r.stage_rep h n k)

theorem final_inputs (h : Realizes P F x u v) :
    Inputs P F r.α 1 (r.finalField u v) := by
  have p : Paths.PredictableField F.predictable (r.finalField u v) := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact amp_meas (u:=fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2)
      (v:=fun z => v z.1.1 z.1.2 z.2) h.pu h.pv _ _
  exact r.inputs p (fun n w => r.amplitude n (x w)) (r.final_rep h)

end Range
end SHEUnified.Group19.Triangle.Slab
end
