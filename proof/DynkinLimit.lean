import StoppedDynkin

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

variable {Y : ℝ → Ω → ℝ}

theorem LocalExp.terminal (r : LocalExp P F p Y T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ ω, expRead (r.Z n) (killedRate p (r.τ n)) t ω ∂P)
      atTop (𝓝 (∫ ω, Y t ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (r.obs n t ht).aestronglyMeasurable) (integrable_const _)
    (fun n => r.bound n t ht) ?_
  filter_upwards [r.cover,ae_all_iff.mpr (fun n => r.read n t ht)] with ω hc he
  apply tendsto_const_nhds.congr'
  filter_upwards [hc] with n hn
  exact (he n (ht.2.trans hn)).symm

theorem LocalExp.initial_identity (r : LocalExp P F p Y T)
    (hi : Integrable (fun z : ℝ × Ω => Y z.1 z.2 * p z.1 z.2) ((slab 0 T).prod P))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioc 0 t, ∫ ω, Y s ω * p s ω ∂P) =
      (∫ ω, Y t ω ∂P) - ∫ ω, Y 0 ω ∂P := by
  let J := fun z : ℝ × Ω => Y z.1 z.2 * p z.1 z.2
  have ht' := Measure.prod_mono (slab_mono (le_refl 0) ht.2) (le_refl P)
  have hj : Integrable J ((slab 0 t).prod P) := hi.mono_measure ht'
  have hlim : Tendsto (fun n => ∫ z, r.mask n z ∂(slab 0 t).prod P) atTop
      (𝓝 (∫ z, J z ∂(slab 0 t).prod P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖J z‖)
      (fun n => ((r.mask_int hi n).mono_measure ht').aestronglyMeasurable)
      hj.norm (fun n => ae_of_all _ fun z => ?_) ?_
    · by_cases h : z.1 ≤ r.τ n z.2 <;> simp [mask,J,h] <;> positivity
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae r.cover,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hc hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hc] with n hn
      exact (if_pos (hz.2.trans (ht.2.trans hn))).symm
  have h' := (r.terminal ht).sub (r.terminal (t := 0) ⟨le_rfl,ht.1.trans ht.2⟩)
  have eq := tendsto_nhds_unique hlim (h'.congr' (Eventually.of_forall fun n =>
    (r.stop_identity hi n ht).symm))
  rw [integral_prod _ hj] at eq
  exact eq

theorem LocalExp.dynkin (r : LocalExp P F p Y T)
    (hi : Integrable (fun z : ℝ × Ω => Y z.1 z.2 * p z.1 z.2) ((slab 0 T).prod P))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ s in Ioc a b, ∫ ω, Y s ω * p s ω ∂P) =
      (∫ ω, Y b ω ∂P) - ∫ ω, Y a ω ∂P := by
  have he := r.initial_identity hi (t := b) ⟨ha.trans hab,hb⟩
  have h := r.initial_identity hi (t := a) ⟨ha,hab.trans hb⟩
  have hj : IntegrableOn (fun s => ∫ ω, Y s ω * p s ω ∂P) (Ioc 0 T) := hi.integral_prod_left
  have heq := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
    (hj.mono_set (Ioc_subset_Ioc_right (hab.trans hb))) (hj.mono_set (Ioc_subset_Ioc ha hb))
  rw [Ioc_union_Ioc_eq_Ioc ha hab] at heq
  linarith

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.LocalExp.terminal
#print axioms Unified.Theory13.DC30.LocalExp.terminal
#check Unified.Theory13.DC30.LocalExp.initial_identity
#print axioms Unified.Theory13.DC30.LocalExp.initial_identity
#check Unified.Theory13.DC30.LocalExp.dynkin
#print axioms Unified.Theory13.DC30.LocalExp.dynkin
