import TriHeatSite

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}
omit [F.IsRightContinuous] [F.IsComplete P] in
theorem predictable_fixed (L : ScalarField Ω → ScalarField Ω)
    (hm : ∀ f, Weighted P F S η f → Weighted P F S η (L f))
    (κ : ℝ≥0) (hκ : κ < 1)
    (hc : ∀ f g, Weighted P F S η f → Weighted P F S η g →
      normη P S η (L f - L g) ≤ κ * normη P S η (f-g)) :
    ∃ f, Weighted P F S η f ∧ ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S] slice (L f) ω := by
  let M : Hilb P F S → Hilb P F S := fun x => pack (hm _ (unweight_ok η x))
  have hM : ContractingWith κ M := by
    refine ⟨hκ,fun x y => ?_⟩
    unfold M
    rw [pack_dist,← unpack_dist η]
    exact hc _ _ (unweight_ok η x) (unweight_ok η y)
  let x := hM.fixedPoint M
  refine ⟨unweight η x,unweight_ok η x,?_⟩
  have e : pack (hm _ (unweight_ok η x)) = x := hM.fixedPoint_isFixedPt
  have hu := unpack_pack (hm _ (unweight_ok η x))
  rw [e] at hu
  exact hu

def heat (Ω : Type*) (ν : FiniteMeasure ℝ) : ScalarField Ω :=
  fun t _ y => HeatStart.evolve ν t y

theorem heat_eq (S : ℝ≥0) (ν : FiniteMeasure ℝ) (ω : Ω) :
    slice (heat Ω ν) ω =ᵐ[Clock.spaceTime S] ⇑(Conv.init S ν) := by
  filter_upwards [strip_time S,Conv.init_ae S ν] with z hz he
  simp [slice,heat,Real.coe_toNNReal _ hz.1.le,he]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem heat_weighted (ν : FiniteMeasure ℝ) (hη : 0 < η) : Weighted P F S η (heat Ω ν) := by
  refine ⟨?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1:ℝ)) :=
      NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F:=F)).comp measurable_fst)
    exact (RegularizedBounds.evolve_meas ν).comp (ht.prodMk measurable_snd)
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
  have hm : MemLp (⇑(Conv.init S ν)) 2 (Clock.spaceTime S) :=
    (Lp.memLp (Conv.init S ν)).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  unfold LinearInputs16.energy
  simp_rw [fun ω : Ω => cost_congr (heat_eq S ν ω) η]
  rw [lintegral_const,measure_univ,mul_one]
  exact cost_finite hm hη

def scalar (Ω : Type*) (c : ℝ) : ScalarField Ω := fun _ _ _ => c

theorem scalar_mul (F : Filtration ℝ≥0 m) (c : ℝ) :
    Theory10.Multiplier F univ (scalar Ω c) |c| :=
  ⟨measurable_const,abs_nonneg _,fun _ _ _ => (Real.norm_eq_abs _).le,
    fun _ _ _ hy => (hy (mem_univ _)).elim⟩

variable (B : Integral P F S)
def lipRate (B : Integral P F S) (c η : ℝ) :=
  Real.sqrt LinearInputs16.coeff * Real.sqrt (B.a:ℝ) * |(1:ℝ)| * η ^ (-(1/4):ℝ) +
    2 * |c| / η

theorem choose_rate (B : Integral P F S) (c l : ℝ) :
    ∃ η : ℝ, 0 < η ∧ lipRate B c η * l < 1 := by
  have ht : Tendsto (fun η => lipRate B c η * l) atTop (𝓝 0) := by
    have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul
      (Real.sqrt LinearInputs16.coeff * Real.sqrt (B.a:ℝ) * |(1:ℝ)|)).add
      ((tendsto_const_nhds (x:=2 * |c|)).div_atTop tendsto_id)
    simpa only [lipRate,Function.comp_def,id_eq,mul_zero,zero_add,zero_mul] using he.mul_const l
  exact ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists

end SHEUnified.TriHeat
end
