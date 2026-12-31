import Unified.DotTakeover.Survival.G19Difference

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

open Unified.Local18
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {s t r R : ℝ}
    {J A : Set ℝ}

variable {d j k C : ℝ} {n : ℕ}

def later (i : ℕ) (s : ℝ) := ((⌊s*((i:ℝ)+1)⌋₊:ℝ)+1)/((i:ℝ)+1)

theorem later_right (hs : 0 ≤ s) :
    Tendsto (fun i => later i s) atTop (𝓝[>] s) := by
  have l (i) : s < later i s := by
    rw [later,lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one _
  have r (i) : later i s ≤ s+1/((i:ℝ)+1) := by
    rw [later,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall l⟩
  have z : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have p := z.const_add s
  rw [add_zero] at p
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds p (fun i => (l i).le) r

theorem slab_meas (h : ReadPaths P F X μ) (ht : 0 < t) (fin : volume A ≠ ∞)
    (E : Set Ω) (k : ℝ) (n : ℕ) :
    AEStronglyMeasurable (slabRead X A t k n) (averageSpace P E n) := by
  let z := fun (i l : ℕ) => ((l:ℝ)+1)/((i:ℝ)+1)
  let a := (t^(k+1/2))⁻¹
  let f := fun i (p : ℕ × Ω) =>
    if z i p.1 < t then a * heatAt X t A (z i p.1) p.2 else (0:ℝ)
  have mf (i) : Measurable (f i) := by
    apply measurable_from_prod_countable_right
    intro l
    by_cases b : z i l < t
    · simp only [f,ite_eq_left b]
      exact measurable_const.mul ((pair_meas (sub_pos.mpr b) A).comp h.1.ad.measurable)
    simp only [f,ite_eq_right b]
    exact measurable_const
  let idx := fun (i : ℕ) (p : ℝ × Ω) => ⌊sliceTime t n p.1 * ((i:ℝ)+1)⌋₊
  have mi (i) : Measurable (idx i) :=
    by unfold idx sliceTime; fun_prop
  let g := fun i (p : ℝ × Ω) => f i (idx i p,p.2)
  have mg (i) : Measurable (g i) := (mf i).comp ((mi i).prodMk measurable_snd)
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun i => (mg i).aestronglyMeasurable)
  have onTime : ∀ᵐ p ∂averageSpace P E n, p.1 ∈ timeSlab n :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (show MeasurableSet (timeSlab n) from measurableSet_Ioc))
  have path : ∀ᵐ p ∂averageSpace P E n,
      ∀ (t : ℝ) (A : Set ℝ), volume A ≠ ∞ → ∀ s : ℝ, 0 ≤ s → s < t →
        Tendsto (fun u => heatAt X t A u p.2) (𝓝[>] s) (𝓝 (heatAt X t A s p.2)) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae h.2)
  filter_upwards [onTime,path] with p hp right
  let u := sliceTime t n p.1
  have lo : 0 ≤ u := (past_bounds ht n).1.trans (stage_time ht hp).1
  have hi : u < t := (stage_time ht hp).2.trans_lt (past_bounds ht _).2
  have lim := later_right lo
  refine (((right t A fin u lo hi).comp lim).const_mul a).congr' ?_
  filter_upwards [lim.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi))] with i hl
  change a * heatAt X t A (later i u) p.2 =
    if later i u < t then a * heatAt X t A (later i u) p.2 else 0
  exact (if_pos hl).symm

theorem slab_integrable (h : ReadPaths P F X μ) (ht : 0 < t)
    (ha : MeasurableSet A) (fin : volume A ≠ ∞) (k : ℝ)
    {E : Set Ω} (me : MeasurableSet[F (pastTime t n).toNNReal] E) :
    Integrable (slabRead X A t k n) (averageSpace P E n) := by
  letI : IsFiniteMeasure (volume.restrict (timeSlab n)) := by unfold timeSlab; infer_instance
  let a := (t^(k+1/2))⁻¹
  have pa : 0 < a := by unfold a; positivity
  have tm : ∀ᵐ u ∂volume.restrict (timeSlab n), u ∈ timeSlab n := ae_restrict_mem measurableSet_Ioc
  refine (integrable_prod_iff (slab_meas h ht fin E k n)).mpr ⟨?_,?_⟩
  · filter_upwards [tm] with u hu
    have l := (past_bounds ht n).1.trans (stage_time ht hu).1
    have b := (stage_time ht hu).2.trans_lt (past_bounds ht _).2
    exact ((h.1.current _ _ l b A ha).const_mul a).integrableOn
  refine (integrable_const (a * ∫ ω in E, heatAt X t A (pastTime t n) ω ∂P)).congr ?_
  filter_upwards [tm] with u hu
  have eq (ω : Ω) : ‖slabRead X A t k n (u,ω)‖ = a * heatAt X t A (sliceTime t n u) ω :=
    Real.norm_of_nonneg (mul_nonneg pa.le (charge_nonneg _ _ _))
  simp_rw [eq]
  rw [integral_const_mul,early_mean h.1 ht ha me hu]

def poleSlab (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (J : Set ℝ)
    (R t k d j C : ℝ) (n : ℕ) : Prop :=
  ∀ E : Set Ω, MeasurableSet[F (pastTime t n).toNNReal] E →
    poleBound (averageSpace P E n) (slabRead X (stageSet J R t n) t k n)
      (slabRead X (stageSet J R t (n+1)) t k n) d j C
      ((t^(k+1/2))⁻¹ * (∫ w in E, amount X J R t n w ∂P)) n

theorem slab_of_poles (h : ReadPaths P F X μ) (ht : 0 < t) (ne : J.Nonempty)
    (w : shortWidth J t) (cost : poleSlab P F X J R t k d j C n) :
    SlabInput P F X J R t k d j C n := by
  intro E me
  have i (l) := slab_integrable h ht (stage_meas J R t l) (stage_fin ne w R l) k me
  exact ⟨i n,(i (n+1)).indicator₀ (nullMeasurableSet_le (i n).aemeasurable aemeasurable_const),
    cost E me⟩

theorem level_formula (t k d j C : ℝ) (n : ℕ) :
    level t k d j C n = barrierStart d j C * t^(k+1/2) * (2:ℝ)^(-(n:ℝ)/d) := by
  have e : -(n:ℝ)/d = -(d⁻¹*(n:ℝ)) := by ring
  rw [level,barrier,stepRatio,e,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),inv_pow]
  ring

theorem crossing_sup (X : Paths.Process Ω) (A : Set ℝ) (hr : 0 < r) (t B : ℝ) (w : Ω)
    (bd : BddAbove ((fun u => heatAt X t A u w) '' Icc (t-r) (t-r/2))) :
    w ∈ crossing X t r A B ↔ B ≤ sSup ((fun u => heatAt X t A u w) '' Icc (t-r) (t-r/2)) := by
  have ne : ((fun u => heatAt X t A u w) '' Icc (t-r) (t-r/2)).Nonempty :=
    (nonempty_Icc.mpr (by linarith)).image _
  constructor
  · intro hit
    by_contra! bad
    obtain ⟨u,hu,p⟩ := hit _ bad
    exact p.not_ge (le_csSup bd (mem_image_of_mem _ hu))
  intro high c hc
  obtain ⟨_,⟨u,hu,rfl⟩,p⟩ := (lt_csSup_iff bd ne).mp (hc.trans_le high)
  exact ⟨u,hu,p⟩

end SHEUnified.Group19
end

#check @SHEUnified.Group19.later
#print axioms SHEUnified.Group19.later
#check @SHEUnified.Group19.later_right
#print axioms SHEUnified.Group19.later_right
#check @SHEUnified.Group19.slab_meas
#print axioms SHEUnified.Group19.slab_meas
#check @SHEUnified.Group19.slab_integrable
#print axioms SHEUnified.Group19.slab_integrable
#check @SHEUnified.Group19.poleSlab
#print axioms SHEUnified.Group19.poleSlab
#check @SHEUnified.Group19.slab_of_poles
#print axioms SHEUnified.Group19.slab_of_poles
#check @SHEUnified.Group19.level_formula
#print axioms SHEUnified.Group19.level_formula
#check @SHEUnified.Group19.crossing_sup
#print axioms SHEUnified.Group19.crossing_sup
