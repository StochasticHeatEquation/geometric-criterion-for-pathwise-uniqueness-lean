import Unified.MildSpaceTime
import Unified.ConvRepresentation
import Unified.ConvMild

/-! Local replay of g08 0c7287f07 RestartKernel, RestartAverage, RestartDensity
and deterministic tests from RestartDriver. Retain the L² identity before taking representatives. -/
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local17.ShortRestart
open Mild Gaussian
variable {T r : ℝ≥0} {s : ℝ} {G : Mild.Source}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
    {J : Mild.Test → Ω → ℝ} {Y : Clock.Trajectory}

def tailTest (r : ℝ≥0) (f : Mild.Test) : Mild.Test :=
  fun z => if r < z.1 then f z else 0

theorem tail_good {f : Mild.Test} (hf : Good f) (r : ℝ≥0) : Good (tailTest r f) := by
  obtain ⟨hm,B,hb⟩ := hf
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_fst) hm measurable_const,
    B,fun z => ?_⟩
  unfold tailTest
  split
  · exact hb z
  · simpa using (norm_nonneg _).trans (hb z)

theorem kernel_split (G : Mild.Source) (hr : (r:ℝ) < s) :
    backward r s (G.slice s) + tailTest r (G.kernel s) = G.kernel s := by
  have h : r ≤ s.toNNReal := NNReal.coe_le_coe.mp (hr.le.trans (Real.le_coe_toNNReal s))
  funext z
  simp only [Pi.add_apply,tailTest,Mild.Source.kernel,backward,onTime,indicator,mem_Ioc]
  split_ifs <;> simp <;> grind

theorem kernel_zero (G : Mild.Source) (hr : s ≤ (r:ℝ)) :
    tailTest r (G.kernel s) = 0 := by
  have h := Real.toNNReal_le_iff_le_coe.mpr hr
  funext z
  simp only [Pi.zero_apply,tailTest,Mild.Source.kernel,backward,onTime,indicator,mem_Ioc]
  split_ifs <;> grind

def warm (G : Mild.Source) (r : ℝ≥0) (ν : FiniteMeasure ℝ) (s : ℝ) :=
  Gaussian.pair ν (heat (G.slice s) (s-r))

def output (G : Mild.Source) (r : ℝ≥0) (Y : Clock.Trajectory) (s : ℝ) :=
  if (r:ℝ) ≤ s then Gaussian.pair (Y s.toNNReal) (G.slice s) - warm G r (Y r) s else 0

theorem at_fixed (op : Mild.Operator P X T J) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (G : Mild.Source) (r : ℝ≥0) (hs : s ∈ Ioc (0:ℝ) T) :
    (fun ω => output G r (fun b => X b ω) s) =ᵐ[P] J (tailTest r (G.kernel s)) := by
  by_cases h : (r:ℝ) < s
  · have ho := op.restrict (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    have hr := op.restrict (NNReal.coe_le_coe.mp (h.le.trans hs.2))
    have ha := op.add (backward_good r s (G.slice s))
      (tail_good (f := G.kernel s) (backward_good _ _ _) r)
    rw [kernel_split G h] at ha
    filter_upwards [ha,ho.terminal hc hi _ (G.slice_integrable s),
      hr.smoothed_average hc hi h _ (G.slice_integrable s)] with ω he hy hx
    rw [Real.coe_toNNReal _ hs.1.le] at hy
    change J (backward s.toNNReal s (G.slice s)) ω = _ at he
    rw [output,ite_eq_left h.le,warm,hy,hx,he,Pi.add_apply]
    ring
  · rw [kernel_zero G (not_lt.mp h)]
    filter_upwards [op.zero] with ω hw
    rw [hw,Pi.zero_apply,output]
    split
    · rename_i hh
      rw [le_antisymm (not_lt.mp h) hh,warm,Real.toNNReal_coe,sub_self,
        show heat (G.slice r) 0 = G.slice r from funext (heat_zero _),sub_self]
    · rfl

end Unified.Local17.ShortRestart
end

open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local17.ShortRestart
open Mild Gaussian
variable {T r : ℝ≥0} {s : ℝ} {G : Mild.Source}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
    {J : Mild.Test → Ω → ℝ} {Y : Clock.Trajectory}

theorem heat_continuous (G : Mild.Source) (r : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ => heat (G.slice p.1) (p.1-r) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_of_dominated (F := fun p : ℝ × ℝ => fun z =>
    G.g (p.1,Real.sqrt (p.1-r) * z + p.2)) (bound := fun _ => G.B)
    (.of_forall fun p => (G.cont.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun p => ae_of_all _ fun _ => G.bound p.1 _) (integrable_const _) ?_
  filter_upwards with z
  exact (G.cont.comp (continuous_fst.prodMk (by fun_prop))).continuousAt

theorem warm_cont (G : Mild.Source) (r : ℝ≥0) (ν : FiniteMeasure ℝ) :
    Continuous (warm G r ν) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine continuousAt_of_dominated (F := fun q => heat (G.slice q) (q-r)) (bound := fun _ => G.B)
    (.of_forall fun t => ((heat_continuous G r).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ fun _ => (heat_bound _ _ _).trans (G.slice_bound t))
    (integrable_const _) ?_
  filter_upwards with x
  exact (G.eval_heat (fun q => q-r) (by fun_prop) x).continuousAt

theorem output_right (G : Mild.Source) (r : ℝ≥0) (hy : IsCadlag Y) (s : ℝ) :
    ContinuousWithinAt (output G r Y) (Ici s) s := by
  by_cases h : (r:ℝ) ≤ s
  · apply ((G.path_right hy s).sub (warm_cont G r (Y r)).continuousWithinAt).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [output,Pi.sub_apply,ite_eq_left (h.trans (show s ≤ t from ht))]
    · simp [output,h]
  · apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with t ht
      simp [output,not_le.mpr (show t < (r:ℝ) from ht)]
    · simp [output,h]

theorem average (op : Mild.Operator P X T J) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (G : Mild.Source) (r : ℝ≥0) :
    Good (tailTest r (G.potential T)) ∧ ∀ᵐ ω ∂P,
      J (tailTest r (G.potential T)) ω =
        ∫ s in Ioc (0:ℝ) T, output G r (fun b => X b ω) s := by
  let K := fun s => tailTest r (G.kernel s)
  have hb (s : ℝ) (_ : s ∈ Ioc (0:ℝ) T) (z : ℝ≥0 × ℝ) : ‖K s z‖ ≤ G.B := by
    unfold K tailTest
    split
    · exact (backward_bound _ _ _ z).trans (G.slice_bound s)
    · simpa using G.pos
  have hk (z : ℝ≥0 × ℝ) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) :
      ContinuousWithinAt (fun q => K q z) (Ici s) s := by
    by_cases hz : r < z.1
    · simpa only [K,tailTest,ite_eq_left hz] using G.kernel_right z s hs
    · simp only [K,tailTest,ite_eq_right hz]
      exact continuousWithinAt_const
  have he : (fun z => ∫ s in Ioc (0:ℝ) T, K s z) = tailTest r (G.potential T) := by
    funext z
    by_cases hz : r < z.1 <;> simp [K,tailTest,hz,Mild.Source.potential]
  rw [← he]
  refine op.time_average (fun s _ => (tail_good (f := G.kernel s) (backward_good _ _ _) r).1)
    hb hk (fun s hs => at_fixed op hc hi G r hs) ?_
  filter_upwards [hc] with ω hw
  obtain ⟨B,hB⟩ := G.path_bound hw T
  refine ⟨fun s _ => output_right G r hw s, max 0 (B + G.B * (X r ω).mass),fun s hs => ?_⟩
  unfold output
  split
  · exact le_max_of_le_right ((norm_sub_le _ _).trans (add_le_add (hB s hs)
      (Clock.pairing_bound (fun x => (heat_bound _ _ x).trans (G.slice_bound s)) _)))
  · simp

theorem duality (op : Mild.Operator P X T J) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (hp : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ f : ℝ → ℝ,
      Gaussian.pair (X s.toNNReal ω) f = ∫ x, f x * (u s.toNNReal ω x : ℝ))
    (G : Mild.Source) (r : ℝ≥0) :
    Good (tailTest r (G.potential T)) ∧ ∀ᵐ ω ∂P,
      (∫ s in Ioc (r:ℝ) T, G.observe u ω s) =
        (∫ s in Ioc (r:ℝ) T, warm G r (X r ω) s) + J (tailTest r (G.potential T)) ω := by
  obtain ⟨hg,he⟩ := average op hc hi G r
  refine ⟨hg,?_⟩
  filter_upwards [hc,he,hp] with ω hw hx hy
  let A := fun s : ℝ => pair (X s.toNNReal ω) (G.slice s)
  have hs : Ioc (r:ℝ) T ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc r.coe_nonneg le_rfl
  have ho : G.observe u ω =ᵐ[volume.restrict (Ioc (r:ℝ) T)] A :=
    ae_restrict_of_ae_restrict_of_subset hs (hy.mono fun s h => (h (G.slice s)).symm)
  obtain ⟨B,hB⟩ := G.path_bound hw T
  have h1 : IntegrableOn A (Ioc (r:ℝ) T) :=
    (integrableOn_of_right_bounded (fun s _ => G.path_right hw s) hB).mono_set hs
  have h2 : IntegrableOn (warm G r (X r ω)) (Icc (r:ℝ) T) volume := (warm_cont G r (X r ω)).integrableOn_Icc (a := (r:ℝ)) (b := (T:ℝ))
  have ha : output G r (fun b => X b ω) =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      (Ioc (r:ℝ) T).indicator (fun s => A s - warm G r (X r ω) s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    rcases lt_trichotomy s (r:ℝ) with hl|hl|hl
    · simp [output,hl.not_ge,hl.not_gt]
    · subst s
      simp [output,warm,show heat (G.slice r) 0 = G.slice r from funext (heat_zero _)]
    · simp [output,hl.le,hl,h.2,A]
  rw [integral_congr_ae ho,hx,integral_congr_ae ha,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hs,integral_sub h1 (h2.mono_set Ioc_subset_Icc_self),add_sub_cancel]

end Unified.Local17.ShortRestart
end

open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local17.ShortRestart
open Mild Gaussian
variable {T r : ℝ≥0} {s : ℝ} {G : Mild.Source}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
    {J : Mild.Test → Ω → ℝ} {Y : Clock.Trajectory}
variable {M : ℝ≥0 → Ω → Conv.Space}

def initialPart (T r : ℝ≥0) (ν : FiniteMeasure ℝ) : Conv.Space :=
  ∫ y, Conv.atom T r y ∂(ν : Measure ℝ)

theorem initial_pair (G : Mild.Source) (T r : ℝ≥0) (ν : FiniteMeasure ℝ) :
    inner ℝ (Conv.test G) (initialPart T r ν) = ∫ s in Ioc (r:ℝ) T, warm G r ν s := by
  have hi : Integrable (Function.uncurry (fun s : ℝ => heat (G.slice s) (s-r)))
      ((volume.restrict (Ioc (r:ℝ) T)).prod (ν : Measure ℝ)) :=
    (integrable_const G.B).mono' (heat_continuous G r).aestronglyMeasurable
      (ae_of_all _ fun p => (heat_bound _ _ _).trans (G.slice_bound p.1))
  rw [initialPart,← integral_inner (Conv.atom_integrable T r ν)]
  simp_rw [Conv.atom_pair_integral]
  exact (integral_integral_swap hi).symm

theorem initial_ae (T r : ℝ≥0) (ν : FiniteMeasure ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (r:ℝ) < p.1 → p.1 < (T:ℝ) →
      initialPart T r ν p = HeatStart.evolve ν (p.1-r) p.2 := by
  let V (z : ℝ × ℝ × ℝ) := if (r:ℝ) < z.2.1 ∧ z.2.1 < (T:ℝ)
      then heatKernel (z.2.1-r) (z.1-z.2.2) else 0
  have hm : Measurable V := by
    unfold V heatKernel
    have hs : Measurable (fun z : ℝ × ℝ × ℝ => z.2.1) := measurable_fst.comp measurable_snd
    refine Measurable.ite (hs (measurableSet_Ioo (a := (r:ℝ)) (b := (T:ℝ)))) ?_ measurable_const
    refine Measurable.ite (measurableSet_lt (measurable_const (a := (0:ℝ)))
      (hs.sub measurable_const)) ?_ measurable_const
    fun_prop
  have hv (y : ℝ) : (fun p => V (y,p)) =ᵐ[volume] Conv.atom T r y := (Conv.atom_ae T r y).symm
  filter_upwards [Parametric.integral_ae (Conv.atom_integrable T r ν) hm hv] with p hp
  intro hl hu
  refine hp.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  unfold V
  rw [ite_eq_left (And.intro hl hu),← neg_sub p.2 y,heatKernel_neg]

def density (r T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) : ℝ × ℝ → ℝ :=
  (Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ)).indicator (fun p => (u p.1.toNNReal ω p.2 : ℝ))

omit m in
theorem density_int {ω : Ω} (hi : Integrable (Conv.field T u ω) volume) (r : ℝ≥0) :
    Integrable (density r T u ω) volume := by
  have he : density r T u ω = (Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ)).indicator (Conv.field T u ω) := by
    funext p
    unfold density Conv.field
    by_cases h : p.1 ∈ Ioc (r:ℝ) (T:ℝ)
    · have h' : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := ⟨r.coe_nonneg.trans_lt h.1,h.2⟩
      simp [h,h']
    · simp [h]
  rw [he]
  exact hi.indicator (measurableSet_Ioc.preimage measurable_fst)

omit m in
theorem density_pair {ω : Ω} (hi : Integrable (density r T u ω) volume) (G : Mild.Source) :
    (∫ p, G.g p * density r T u ω p) = ∫ s in Ioc (r:ℝ) T, G.observe u ω s := by
  have he : (volume : Measure (ℝ × ℝ)).restrict (Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ)) =
      (volume.restrict (Ioc (r:ℝ) (T:ℝ))).prod volume := by
    rw [Measure.volume_eq_prod ℝ ℝ,Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext
    simp
  rw [density,integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
    IntegrableOn,he] at hi
  have hg := hi.bdd_mul G.cont.aestronglyMeasurable (ae_of_all _ fun p => G.bound p.1 p.2)
  simp only [density,← indicator_mul_right]
  rw [integral_indicator (measurableSet_Ioc.preimage measurable_fst),he]
  exact integral_prod _ hg

theorem identify_space (hi : ∀ᵐ ω ∂P, Integrable (Conv.field T u ω) volume)
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P, (∫ s in Ioc (r:ℝ) T, G.observe u ω s) =
      inner ℝ (Conv.test G) (initialPart T r (X r ω) + M T ω)) :
    ∀ᵐ ω ∂P, density r T u ω =ᵐ[volume] (initialPart T r (X r ω) + M T ω : Conv.Space) := by
    refine Conv.separate (f := density r T u)
      (k := fun ω => ⇑(initialPart T r (X r ω) + M T ω : Conv.Space))
      (hi.mono fun _ hw => (density_int hw r).locallyIntegrable)
      (.of_forall fun _ => (Lp.memLp _).locallyIntegrable (by norm_num)) fun G => ?_
    filter_upwards [hi,he G] with ω hw hj
    rw [density_pair (density_int hw r),hj,Conv.test_pair]
end Unified.Local17.ShortRestart
end

open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local17.ShortRestart
open Mild Gaussian
open scoped Unified.Conv
variable {T r : ℝ≥0} {s : ℝ} {G : Mild.Source}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
    {J : Mild.Test → Ω → ℝ} {Y : Clock.Trajectory}
variable {M : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} {b : HilbertBasis ι ℝ Conv.Space}

variable {γ : ℝ}

omit m in
theorem white_scalar (G : Mild.Source) :
    (fun s ω y => inner ℝ (Conv.test G) (Tail.window r T (Conv.integrand T γ u) s ω y)) =
      Gaussian.integrand γ u (tailTest r (G.potential T)) := by
  funext s ω y
  by_cases hs : r < s
  · have h0 : 0 < s := (show 0 ≤ r from bot_le).trans_lt hs
    simpa only [Tail.window,Gaussian.integrand,tailTest,mem_Ioc,h0,hs,true_and,ite_true] using
      congrFun (congrFun (congrFun (Conv.integrand_pair G T γ u) s) ω) y
  · simp [Tail.window,Gaussian.integrand,tailTest,hs]

open Stable in
omit m in
theorem jump_scalar (G : Mild.Source) :
    markedSlice (fun ω s y => inner ℝ (Conv.test G) (Conv.integrand T γ u s ω y)) r T univ =
      timeMarkField γ u (tailTest r (G.potential T)) := by
  funext z
  rcases z with ⟨ω,v,y,q⟩
  by_cases hv : r < v
  · have h0 : 0 < v := (show 0 ≤ r from bot_le).trans_lt hv
    simpa [markedSlice,timeMarkField,tailTest,hv,h0,indicator] using
      congrFun (Conv.jump_field (T := T) (γ := γ) (u := u) G) (ω,v,y,q)
  · simp [markedSlice,timeMarkField,tailTest,hv]

theorem clock_tail {c : ℝ} (hf : ∀ᵐ ω ∂P, Tail.clock c 0 T (Conv.integrand T γ u) ω ≠ ∞)
    (r : ℝ≥0) : ∀ᵐ ω ∂P, Tail.clock c r T (Conv.integrand T γ u) ω ≠ ∞ := by
  filter_upwards [hf] with ω hw
  refine ne_top_of_le_ne_top hw ?_
  unfold Tail.clock
  rw [NNReal.coe_zero]
  exact lintegral_mono_set (Ioc_subset_Ioc r.coe_nonneg le_rfl)
end Unified.Local17.ShortRestart
end

#check Unified.Local17.ShortRestart.tailTest
#print axioms Unified.Local17.ShortRestart.tailTest
#check Unified.Local17.ShortRestart.tail_good
#print axioms Unified.Local17.ShortRestart.tail_good
#check Unified.Local17.ShortRestart.kernel_split
#print axioms Unified.Local17.ShortRestart.kernel_split
#check Unified.Local17.ShortRestart.kernel_zero
#print axioms Unified.Local17.ShortRestart.kernel_zero
#check Unified.Local17.ShortRestart.warm
#print axioms Unified.Local17.ShortRestart.warm
#check Unified.Local17.ShortRestart.output
#print axioms Unified.Local17.ShortRestart.output
#check Unified.Local17.ShortRestart.at_fixed
#print axioms Unified.Local17.ShortRestart.at_fixed
#check Unified.Local17.ShortRestart.heat_continuous
#print axioms Unified.Local17.ShortRestart.heat_continuous
#check Unified.Local17.ShortRestart.warm_cont
#print axioms Unified.Local17.ShortRestart.warm_cont
#check Unified.Local17.ShortRestart.output_right
#print axioms Unified.Local17.ShortRestart.output_right
#check Unified.Local17.ShortRestart.average
#print axioms Unified.Local17.ShortRestart.average
#check Unified.Local17.ShortRestart.duality
#print axioms Unified.Local17.ShortRestart.duality
#check Unified.Local17.ShortRestart.initialPart
#print axioms Unified.Local17.ShortRestart.initialPart
#check Unified.Local17.ShortRestart.initial_pair
#print axioms Unified.Local17.ShortRestart.initial_pair
#check Unified.Local17.ShortRestart.initial_ae
#print axioms Unified.Local17.ShortRestart.initial_ae
#check Unified.Local17.ShortRestart.density
#print axioms Unified.Local17.ShortRestart.density
#check Unified.Local17.ShortRestart.density_int
#print axioms Unified.Local17.ShortRestart.density_int
#check Unified.Local17.ShortRestart.density_pair
#print axioms Unified.Local17.ShortRestart.density_pair
#check Unified.Local17.ShortRestart.identify_space
#print axioms Unified.Local17.ShortRestart.identify_space
#check Unified.Local17.ShortRestart.white_scalar
#print axioms Unified.Local17.ShortRestart.white_scalar
#check Unified.Local17.ShortRestart.jump_scalar
#print axioms Unified.Local17.ShortRestart.jump_scalar
#check Unified.Local17.ShortRestart.clock_tail
#print axioms Unified.Local17.ShortRestart.clock_tail
