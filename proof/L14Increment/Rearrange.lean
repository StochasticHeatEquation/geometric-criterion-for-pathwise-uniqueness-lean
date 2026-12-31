import L14Gap.Split

/-! A deterministic recoupling of a single finite Pareto mark. The lower
quantile is q. The upper quantile uses the branch q/p on the common
part. On the complement the maximum fills the missing interval at d. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {d p q A B α γ σ : ℝ}

/-- Lebesgue mass of quantiles. Its mass is 1-d, not one. -/
def quantiles (d : ℝ) : Measure ℝ := volume.restrict (Ioc d 1)

instance (d : ℝ) : IsFiniteMeasure (quantiles d) := by
  unfold quantiles
  infer_instance

def rearrange (d p q : ℝ) : ℝ :=
  if d < p ∧ p < 1 then
    if q ≤ p then q / p else max (q-p+d) ((q-p)/(1-p))
  else q

theorem rearrange_meas {E : Type*} [MeasurableSpace E] {P Q : E → ℝ}
    (d : ℝ) (hp : Measurable P) (hq : Measurable Q) :
    Measurable (fun e => rearrange d (P e) (Q e)) := by
  unfold rearrange
  exact Measurable.ite ((measurableSet_lt measurable_const hp).inter
    (measurableSet_lt hp measurable_const))
    (Measurable.ite (measurableSet_le hq hp) (hq.div hp)
      (((hq.sub hp).add_const d).max ((hq.sub hp).div (measurable_const.sub hp)))) hq

theorem rearrange_mem (hd : 0 ≤ d) (p : ℝ) (hq : q ∈ Ioc d 1) :
    rearrange d p q ∈ Ioc d 1 := by
  unfold rearrange
  split
  · rename_i h
    have hpos := hd.trans_lt h.1
    split
    · rename_i l
      exact ⟨(lt_div_iff₀ hpos).mpr ((mul_le_of_le_one_right hd h.2.le).trans_lt hq.1),
        (div_le_one hpos).mpr l⟩
    · rename_i l
      exact ⟨lt_max_of_lt_left (by linarith), max_le (by linarith [h.1,hq.2])
        ((div_le_one (sub_pos.mpr h.2)).mpr (by linarith [hq.2]))⟩
  · exact hq

private theorem preimage_cut (hd : 0 ≤ d) (hp : d < p) (h1 : p < 1)
    {t : ℝ} (t1 : t ≤ 1) :
    rearrange d p ⁻¹' Iic t ∩ Ioc d 1 =
      Ioc d (t*p) ∪ Ioc p (p + min (t-d) (t*(1-p))) := by
  have pp := hd.trans_lt hp
  have l := mul_le_of_le_one_left pp.le t1
  have r := mul_le_of_le_one_left (sub_nonneg.mpr h1.le) t1
  ext q
  simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioc,mem_union,rearrange,
    ite_eq_left (And.intro hp h1),← sub_le_iff_le_add',le_min_iff]
  by_cases e : q ≤ p
  · rw [ite_eq_left e,div_le_iff₀ pp]
    constructor
    · exact fun h => Or.inl ⟨h.2.1,h.1⟩
    · rintro (h|h)
      · exact ⟨h.2,h.1,e.trans h1.le⟩
      · exact (e.not_gt h.1).elim
  rw [ite_eq_right e,max_le_iff,div_le_iff₀ (sub_pos.mpr h1)]
  constructor
  · exact fun h => Or.inr ⟨lt_of_not_ge e,by linarith [h.1.1],by linarith [h.1.2]⟩
  · rintro (h|h)
    · exact (e (h.2.trans l)).elim
    · exact ⟨⟨by linarith [h.2.1],by linarith [h.2.2]⟩,hp.trans h.1,by linarith [h.2.2]⟩

/-- Each upper mark has exactly the same law as the input mark, for
every deterministic choice of p including 0 and 1. -/
theorem preserve (hd : 0 ≤ d) (p : ℝ) :
    MeasurePreserving (rearrange d p) (quantiles d) (quantiles d) := by
  have hm : Measurable (rearrange d p) := rearrange_meas d measurable_const measurable_id
  refine ⟨hm,?_⟩
  by_cases h : d < p ∧ p < 1
  swap
  · rw [show rearrange d p = id from funext fun x => ite_eq_right h,Measure.map_id]
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm measurableSet_Iic,quantiles,Measure.restrict_apply
    (hm measurableSet_Iic),Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt t d with td|dt
  · congr 1
    ext q
    constructor
    · exact fun l => ((rearrange_mem hd p l.2).1.not_ge (le_trans l.1 td)).elim
    · exact fun l => (l.2.1.not_ge (le_trans l.1 td)).elim
  rcases le_or_gt 1 t with ot|to'
  · congr 1
    ext q
    exact ⟨fun l => ⟨l.2.2.trans ot,l.2⟩,fun l => ⟨(rearrange_mem hd p l.2).2.trans ot,l.2⟩⟩
  have dis : Disjoint (Ioc d (t*p)) (Ioc p (p + min (t-d) (t*(1-p)))) := by
    exact Set.disjoint_left.mpr fun q l u =>
      u.1.not_ge (l.2.trans (mul_le_of_le_one_left (hd.trans h.1.le) to'.le))
  have cut : Iic t ∩ Ioc d 1 = Ioc d t := by
    ext q
    exact ⟨fun l => ⟨l.2.1,l.1⟩,fun l => ⟨l.2,l.1,l.2.trans to'.le⟩⟩
  rw [preimage_cut hd h.1 h.2 to'.le,cut,measure_union dis measurableSet_Ioc,
    Real.volume_Ioc,Real.volume_Ioc,Real.volume_Ioc,add_sub_cancel_left]
  rcases le_total (t*p) d with l|l
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr l),zero_add,min_eq_left (by linarith)]
  rw [min_eq_right (by linarith),← ENNReal.ofReal_add (sub_nonneg.mpr l)
    (mul_nonneg (hd.trans dt.le) (sub_nonneg.mpr h.2.le))]
  congr 1
  ring

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.rearrange_meas
#print axioms SHEUnified.L14Increment.rearrange_mem
#print axioms SHEUnified.L14Increment.preserve
