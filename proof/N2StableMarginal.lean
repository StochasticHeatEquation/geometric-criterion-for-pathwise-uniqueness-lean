import N1StableFinite
import Actual.AtomicCLT
import Mathlib.MeasureTheory.Constructions.Projective

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} (R : MarkedPRM a Q G)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/- The overlap partition of Actual.Partition, for finite-intensity
space-time-mark windows, including all possible overlaps between boxes. -/
def partWindow (A : ι → Window a) (s : ι → Bool) : Window a where
  carrier := {x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true}
  measurable := by
    have he : {x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true} =
        (⋃ i, (A i).carrier) ∩ ⋂ i, (if s i then (A i).carrier else (A i).carrierᶜ) := by
      ext x
      simp only [mem_inter_iff,mem_iUnion,mem_iInter,mem_ofPred_eq]
      exact and_congr_right fun _ => forall_congr' fun i => by cases s i <;> simp
    rw [he]
    apply (MeasurableSet.iUnion fun i => (A i).measurable).inter
    apply MeasurableSet.iInter
    intro i
    split
    · exact (A i).measurable
    exact (A i).measurable.compl
  finite := ne_top_of_le_ne_top (b:=∑ i, intensity a (A i).carrier)
    (ENNReal.sum_ne_top.mpr (fun i _ => (A i).finite))
    ((measure_mono (s:={x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true})
      (t:=⋃ i, (A i).carrier) fun _ h => mem_iUnion.mpr h.1).trans
      (measure_iUnion_fintype_le _ _))

omit [DecidableEq ι] in
theorem disjoint_partWindow (A : ι → Window a) : Pairwise (fun s t =>
    Disjoint (partWindow A s).carrier (partWindow A t).carrier) := by
  intro s t h
  refine disjoint_left.mpr fun x hx hy => h (funext fun i => ?_)
  simpa using (hx.2 i).symm.trans (hy.2 i)

omit [DecidableEq ι] in
theorem has_partWindow (A : ι → Window a) {x : Point} (i : ι) (hx : x ∈ (A i).carrier) :
    ∃ s, x ∈ (partWindow A s).carrier := by
  classical
  exact ⟨fun i => decide (x ∈ (A i).carrier),⟨i,hx⟩,fun i => by simp⟩


private theorem split_windows (A : ι → Window a) :
    (fun ω i => D.N ω (A i).carrier) =ᵐ[P]
      (fun ω i => ∑ s : ι → Bool, if s i then (D.count (partWindow A s) ω : ℝ≥0∞) else 0) := by
  filter_upwards [ae_all_iff.mpr fun i => D.version (A i),
    ae_all_iff.mpr fun s => D.version (partWindow A s)] with ω h h'
  funext i
  have he : (D.N ω).real (A i).carrier =
      ∑ s : ι → Bool, if s i then (D.N ω).real (partWindow A s).carrier else 0 := by
    refine split_size _ _ (disjoint_partWindow A) (fun s => (partWindow A s).measurable)
      (fun s => by rw [h' s]; simp) _ _ ?_
    intro p
    constructor
    · intro hp
      obtain ⟨s,hs⟩ := has_partWindow A i hp
      exact ⟨s,(hs.2 i).mp hp,hs⟩
    · rintro ⟨s,hi,hs⟩
      exact (hs.2 i).mpr hi
  simp only [measureReal_def,h,h',ENNReal.toReal_natCast] at he
  rw [h i]
  have hh : D.count (A i) ω = ∑ s : ι → Bool, if s i then D.count (partWindow A s) ω else 0 :=
    by exact_mod_cast he
  rw [hh]
  push_cast
  rfl

theorem finite_window_law (A : ι → Window a) :
    P.map (fun ω i => D.N ω (A i).carrier) = Q.map (fun ω i => R.N ω (A i).carrier) := by
  let f (n : (ι → Bool) → ℕ) (i : ι) :=
    ∑ s : ι → Bool, if s i then (n s : ℝ≥0∞) else 0
  have hf : Measurable f := measurable_of_countable _
  have hm : Measurable (fun ω s => D.count (partWindow A s) ω) :=
    Measurable.of_eval fun _ => D.measurable _
  have hn : Measurable (fun ω s => R.count (partWindow A s) ω) :=
    Measurable.of_eval fun _ => R.measurable _
  rw [Measure.map_congr (split_windows D A),Measure.map_congr (split_windows R A)]
  change P.map (f ∘ fun ω s => D.count (partWindow A s) ω) =
    Q.map (f ∘ fun ω s => R.count (partWindow A s) ω)
  rw [← Measure.map_map hf hm,← Measure.map_map hf hn]
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun s => (D.measurable (partWindow A s)).aemeasurable)).mp
      (counts_indep D _ (disjoint_partWindow A))
  have he' := (iIndepFun_iff_map_fun_eq_pi_map
    (fun s => (R.measurable (partWindow A s)).aemeasurable)).mp
      (counts_indep R _ (disjoint_partWindow A))
  rw [he,he']
  simp_rw [D.law,R.law]

def windowCode (a : Index) (ν : Measure Point) (A : Window a) := ν A.carrier

lemma measurable_windowCode (a : Index) : Measurable (windowCode a) :=
  Measurable.of_eval fun A => Measure.measurable_coe A.measurable

lemma code_covers (a : Index) :
    (inferInstance : MeasurableSpace (Measure Point)) ≤
      MeasurableSpace.comap (windowCode a) inferInstance := by
  let H := MeasurableSpace.comap (windowCode a) inferInstance
  have hc : Measurable[H] (windowCode a) := Measurable.of_comap_le le_rfl
  refine iSup₂_le fun B hB => Measurable.comap_le ?_
  let W : ℕ → Window a := fun n => ⟨B ∩ spanningSets (intensity a) n,
    hB.inter (measurableSet_spanningSets _ _),
    ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne
      (measure_mono inter_subset_right)⟩
  have he : (fun ν : Measure Point => ν B) = fun ν => ⨆ n, windowCode a ν (W n) := by
    funext ν
    have mon : Monotone (fun n => B ∩ spanningSets (intensity a) n) :=
      fun _ _ h => inter_subset_inter_right _ (monotone_spanningSets _ h)
    change ν B = ⨆ n, ν (B ∩ spanningSets (intensity a) n)
    rw [← mon.measure_iUnion,← inter_iUnion,iUnion_spanningSets,inter_univ]
  rw [he]
  exact Measurable.iSup fun n => (measurable_pi_apply (W n)).comp hc

theorem prm_law : P.map D.N = Q.map R.N := by
  have hd := Measure.measurable_of_measurable_coe D.N D.eval
  have hr := Measure.measurable_of_measurable_coe R.N R.eval
  have hcode : (P.map D.N).map (windowCode a) = (Q.map R.N).map (windowCode a) := by
    rw [Measure.map_map (measurable_windowCode _) hd,Measure.map_map (measurable_windowCode _) hr]
    refine IsProjectiveLimit.unique (α := fun _ : Window a => ℝ≥0∞)
      (P := fun I => (P.map (windowCode a ∘ D.N)).map I.restrict) (fun _ => rfl) ?_
    intro I
    dsimp only
    rw [Measure.map_map I.measurable_restrict ((measurable_windowCode _).comp hr),
      Measure.map_map I.measurable_restrict ((measurable_windowCode _).comp hd)]
    classical
    exact finite_window_law R D (fun i : I => i.val)
  ext B hB
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp (code_covers a B hB)
  rw [← Measure.map_apply (measurable_windowCode _) hS,hcode,
    Measure.map_apply (measurable_windowCode _) hS]

def integralChannel {k : ℕ} (L : Layer a k) (s t : ℝ≥0) (x y : ℝ) (ν : Measure Point) :=
  (∫ z in {z : Point | z.1 ≤ t}, integrand L s t x y z ∂ν) -
    ∫ z in {z : Point | z.1 ≤ t}, integrand L s t x y z ∂intensity a

lemma channel_meas {k : ℕ} (L : Layer a k) (s t : ℝ≥0) (x y : ℝ) :
    Measurable (integralChannel L s t x y) := by
  let B := {z : Point | z.1 ≤ t}
  have hb : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  have hr : Measurable (fun ν : Measure Point => ν.restrict B) := by
    apply Measure.measurable_of_measurable_coe
    intro A ha
    simp only [Measure.restrict_apply ha]
    exact Measure.measurable_coe (ha.inter hb)
  have hm : Measurable (integrand L s t x y) :=
    ((show Measurable (strip s t x y) from measurable_const.indicator
      (measurableSet_Ioc.prod measurableSet_Ioc)).comp
      (measurable_fst.prodMk measurable_snd.fst)).mul ((weight_meas L).comp measurable_snd.snd)
  have hn (z) : 0 ≤ integrand L s t x y z := by
    unfold integrand strip weight
    apply mul_nonneg
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    · exact indicator_nonneg (fun u hu => (L.limits u hu).1) _
  have he (ν : Measure Point) : (∫ z in B, integrand L s t x y z ∂ν) =
      (∫⁻ z in B, ENNReal.ofReal (integrand L s t x y z) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable
  unfold integralChannel
  apply Measurable.sub _ measurable_const
  change Measurable (fun ν : Measure Point => ∫ z in B, integrand L s t x y z ∂ν)
  simp_rw [he]
  exact ((Measure.measurable_lintegral hm.ennreal_ofReal).comp hr).ennreal_toReal

def stableChannels {k : ℕ} (a : Index) (hk : 0 < k) (c : Side) (ν : Measure Point) : Data c :=
  (fun i => integralChannel (truncated a hk) (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2 ν,
   fun i => (ν (Driven.pullback (truncated a hk) (counter a hk i)).carrier).toReal)

lemma stableChannels_meas {k : ℕ} (a : Index) (hk : 0 < k) (c : Side) :
    Measurable (stableChannels a hk c) :=
  (measurable_pi_iff.mpr fun i : Sheet c => channel_meas (truncated a hk)
    (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2).prodMk
    (measurable_pi_iff.mpr fun i : Address c =>
      (Measure.measurable_coe (Driven.pullback (truncated a hk) (counter a hk i)).measurable).ennreal_toReal)

lemma stable_map {k : ℕ} (hk : 0 < k) (c : Side) :
    P.map (stableFinite D hk c) = (P.map D.N).map (stableChannels a hk c) := by
  rw [Measure.map_map (stableChannels_meas _ _ _) (Measure.measurable_of_measurable_coe D.N D.eval)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr fun i : Address c =>
    D.version (Driven.pullback (truncated a hk) (counter a hk i))] with ω hw
  apply Prod.ext
  · funext i
    exact congrFun (read_eq D _ _ _ _ _).symm ω
  · funext i
    simp only [Function.comp_apply,stableChannels,stableFinite,observedCount,Driven.count,hw,
      ENNReal.toReal_natCast]

theorem stable_same_law {k : ℕ} (hk : 0 < k) (c : Side) :
    P.map (stableFinite D hk c) = Q.map (stableFinite R hk c) := by
  rw [stable_map D,stable_map R,prm_law D R]

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    (B : ∀ n, MarkedPRM a (Pn n) (Fn n)) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

include hj in
theorem stable_noise_array_marginal [F.IsComplete P] (c : Side) :
    TendstoInDistribution (fun n => stableFinite (B n) (hp n) c) atTop
      (fullArray D c) Pn P ∧ TightRV Pn (fun n => stableFinite (B n) (hp n) c) := by
  suffices h : TendstoInDistribution (fun n => stableFinite (B n) (hp n) c) atTop
      (fullArray D c) Pn P from ⟨h,tight_of_distribution h⟩
  have h := stable_fixed D hp hj c
  refine ⟨fun n => (stableFinite_meas (B n) (hp n) c).aemeasurable,h.aemeasurable_limit,?_⟩
  apply h.tendsto.congr'
  filter_upwards with n
  exact ProbabilityMeasure.toMeasure_injective (stable_same_law D (B n) (hp n) c)

end Group17.Noise
#print axioms Group17.Noise.prm_law
#print axioms Group17.Noise.stable_same_law
#print axioms Group17.Noise.stable_noise_array_marginal
