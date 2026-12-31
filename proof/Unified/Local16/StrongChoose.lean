import Unified.Local16.StrongDensityCode

/- Parameter measurability without a pre-existing measurable law family.
The geometric approximation is made in the finite heat grid for each
integer horizon, with representatives outside the support fixed by Borel
extension. No universal exceptional set of initial states is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Choose_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot
attribute [local irreducible] readCost densityCode scan Schedule.start
open scoped Unified.Conv
variable {E : Type*} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {q : State → E → Cad} {a γ : ℝ} {b : Fixed a}

private theorem choose_near {K : Type*} [MeasurableSpace K] [PseudoEMetricSpace K]
    [SecondCountableTopology K] [BorelSpace K]
    (g0 : State → K) (hs : Measurable g0) (hq : ∀ μ, Measurable (q μ)) (k : ℕ) :
    ∃ g : Reader E, Measurable g ∧ ∀ μ, ∃ ν, (∀ z, g (μ,z) = q ν z) ∧
      edist (g0 μ) (g0 ν) < (2⁻¹ : ℝ≥0∞)^k := by
  classical
  letI : Nonempty (range g0) := ⟨⟨g0 0,0,rfl⟩⟩
  let u := denseSeq (range g0)
  let c (j : ℕ) := (u j).property.choose
  have hc (j : ℕ) : g0 (c j) = (u j).val := (u j).property.choose_spec
  let p (j : ℕ) (μ : State) := edist (g0 μ) (g0 (c j)) < (2⁻¹ : ℝ≥0∞)^k
  have h (μ : State) : ∃ j, p j μ := by
    let z : range g0 := ⟨g0 μ,μ,rfl⟩
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := EMetric.mem_closure_iff.mp (denseRange_denseSeq _ z)
      ((2⁻¹ : ℝ≥0∞)^k) (pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0)))
    refine ⟨j,?_⟩
    unfold p
    rw [hc]
    exact hj
  refine ⟨fun z => q (c (Nat.find (h z.1))) z.2,?_,fun μ =>
    ⟨c (Nat.find (h μ)),fun _ => rfl,Nat.find_spec (h μ)⟩⟩
  have hmf (i : ℕ) : Measurable (fun z : State × E => q (c i) z.2) := (hq (c i)).comp measurable_snd
  have hmp (i : ℕ) : MeasurableSet {μ | p i μ} := measurableSet_lt
    (hs.edist (measurable_const (a:=g0 (c i))))
    (measurable_const (a:=(2⁻¹ : ℝ≥0∞)^k))
  exact Measurable.find (f:=fun i (z : State × E) => q (c i) z.2)
    (p:=fun i (z : State × E) => p i z.1) hmf
    (fun i => (hmp i).preimage (measurable_fst (α:=State) (β:=E))) (fun (z : State × E) => h z.1)

theorem choose_heat (hq : ∀ μ, Measurable (q μ))
    {T : ℝ≥0} (s : Schedule b γ T) (k : ℕ) :
    ∃ g : Reader E, Measurable g ∧ ∀ μ, ∃ ν, (∀ z, g (μ,z) = q ν z) ∧
      edist (s.start μ) (s.start ν) < (2⁻¹ : ℝ≥0∞)^k := by
  exact choose_near s.start s.start_meas hq k

theorem heat_limit (hq : ∀ μ, Measurable (q μ)) (n : ℕ) (s : Schedule b γ n)
    (hs : s.C ≠ ∞)
    (he : ∀ μ ν, (∫⁻ a, readCost n (q μ a) (q ν a) ∂ρ) ≤ Price s ν μ) :
    ∃ g : ℕ → Reader E, (∀ k, Measurable (g k)) ∧ ∀ μ, ∀ᵐ z ∂ρ,
      Tendsto (fun k => readCost n (q μ z) (g k (μ,z))) atTop (𝓝 0) := by
  choose g mg hg using choose_heat hq s
  refine ⟨g,mg,fun μ => ?_⟩
  let D (k : ℕ) (z : E) := readCost n (q μ z) (g k (μ,z))
  have hd (k) : Measurable (D k) := by
    have hm : Measurable (fun z => g k (μ,z)) := (mg k).comp (measurable_prodMk_left (x:=μ))
    have hp : Measurable (fun z => (q μ z,g k (μ,z))) := (hq μ).prodMk hm
    exact (readCost_meas n).comp hp
  have h (k : ℕ) : (∫⁻ z, D k z ∂ρ) ≤ s.C * (2⁻¹:ℝ≥0∞)^k := by
    obtain ⟨ν,hν,hb⟩ := hg k μ
    simp only [D,hν]
    exact (he μ ν).trans (mul_le_mul_right hb.le _)
  have ht : (∫⁻ z, ∑' k, D k z ∂ρ) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hd i).aemeasurable)]
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum h)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top hs (by norm_num)
  filter_upwards [ae_lt_top (Measurable.tsum hd) ht] with z hz using
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne

theorem choose_family (b : Fixed a) (γ : ℝ) (ha : 0 < a) (ha' : a ≤ 2)
    (hq : ∀ μ, Measurable (q μ)) (hs : ∀ μ, ∀ᵐ z ∂ρ, q μ z ∈ energyPaths)
    (he : ∀ n : ℕ, ∀ s : Schedule b γ n, ∀ μ ν,
      (∫⁻ z, readCost n (q μ z) (q ν z) ∂ρ) ≤ Price s ν μ) :
    ∃ f : Reader E, Measurable f ∧ ∀ μ, ∀ᵐ z ∂ρ, f (μ,z) = q μ z := by
  classical
  let s (n : ℕ) := Classical.choice (schedule_exists b ha ha' γ n)
  choose g mg hg using fun n => heat_limit hq n (s n) ((s n).finite ha ha') (he n (s n))
  let C (z : State × E) (i : ℕ × ℕ) :=
    liminf (fun k => densityCode (g i.1 k z) i) atTop
  have mc : Measurable C := measurable_pi_iff.mpr fun i =>
    Measurable.liminf (f:=fun k z => densityCode (g i.1 k z) i) (fun k =>
      (measurable_pi_apply i).comp (densityCode_meas.comp (mg _ _)))
  obtain ⟨r,mr,hr⟩ := decode_exists
  refine ⟨r ∘ C,mr.comp mc,fun μ => ?_⟩
  filter_upwards [hs μ,ae_all_iff.mpr (fun n => hg n μ)] with z hz h
  have hc : C (μ,z) = densityCode (q μ z) := by
    funext i
    exact (code_limit (h i.1) i.2).liminf_eq
  exact (congrArg r hc).trans (hr _ hz)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {X : Paths.Process Ω} {N : Ω → E} {μ : State} {g : E → Cad}
    {d : Driver P F a}

theorem support_of_solution (x : SchemePath d b.scheme γ μ X u) (hp : MeasurePreserving N P ρ)
    (hg : Measurable g) (he : ∀ᵐ w ∂P, ∀ t, (g (N w)).val t = X t w) :
    ∀ᵐ z ∂ρ, g z ∈ energyPaths := by
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (energyPaths_meas.preimage hg)).mpr
  have h := window_of_path (b:=b) x
  have hd := density_congr (X:=g ∘ N) (path_equation x).2.1.leftDensity he
  have hn (n : ℕ) : ∀ᵐ w ∂P, eLpNorm (realField u w) 2 (Clock.spaceTime n) < ∞ := by
    apply ae_lt_top _ (h.finite n)
    simp_rw [norm_two h.pred]
    exact ((accrued_past h.pred 2 n).mono (F.le n) le_rfl).pow_const _
  filter_upwards [Measure.ae_ae_of_ae_prod hd,ae_all_iff.mpr hn] with w hw hf
  obtain ⟨hv,hv'⟩ := scan_agrees (ω:=w) (x:=g (N w)) h.pred hw
  refine ⟨hv,fun n => ?_⟩
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),eLpNorm_congr_ae (hv' n)]
  exact hf n

end Unified.Local16.Strong

#check @Unified.Local16.Strong.choose_heat
#print axioms Unified.Local16.Strong.choose_heat
#check @Unified.Local16.Strong.heat_limit
#print axioms Unified.Local16.Strong.heat_limit
#check @Unified.Local16.Strong.choose_family
#print axioms Unified.Local16.Strong.choose_family
#check @Unified.Local16.Strong.support_of_solution
#print axioms Unified.Local16.Strong.support_of_solution
