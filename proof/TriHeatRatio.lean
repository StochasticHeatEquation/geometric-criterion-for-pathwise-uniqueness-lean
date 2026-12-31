import TriHeatCaps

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

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

open Unified.Stable Unified.Theory10
variable {δ : Stable.Index} {D : MarkedPRM δ P F} {M : ℝ}
theorem gField_off (h : RootAux.Admissible a γ) (k : ℕ) (u : Paths.Field Ω)
    (f : ScalarField Ω) (t : ℝ≥0) (ω : Ω) {y : ℝ} (hy : y ∉ active k) :
    gField h k u f t ω y = 0 := by
  have hn : ¬ |y| ≤ (k:ℝ) := fun e => hy (abs_le.mp e)
  simp [gField_eq,Range.actual,hn]

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem ratio_multiplier (h : RootAux.Admissible a γ) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (hf : PredictableField F f) :
    Multiplier F (active k) (coeffRatio h k u f) ((constants h).slope k) := by
  refine ⟨((constants h).stage_bounded hk hu (pred_pos hf) 0 1).pred_b,
    (constants h).slope_nn k,?_,?_⟩
  · intro t ω y
    have e := (coeffRatio_spec h hk u f t ω y).1
    rw [Real.norm_eq_abs,abs_of_nonneg e.1]
    exact e.2
  intro t ω y hy
  change gField h k u f t ω y / (pos f t ω y : ℝ) = 0
  rw [gField_off h k u f t ω hy,zero_div]

def divided (h : RootAux.Admissible a γ) (k : ℕ) (u : Paths.Field Ω)
    (f g : ScalarField Ω) : ScalarField Ω := (gField h k u f - gField h k u g) / (f-g)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem divided_multiplier (h : RootAux.Admissible a γ) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (hf : PredictableField F f)
    (hg : PredictableField F g) :
    Multiplier F (active k) (divided h k u f g) ((constants h).slope k) := by
  refine ⟨?_,(constants h).slope_nn k,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.div (pred_sub (pred_gField h k hu hf) (pred_gField h k hu hg))
      (pred_sub hf hg)
  · intro t ω y
    simp only [divided,Pi.div_apply,Pi.sub_apply,norm_div]
    by_cases he : f t ω y - g t ω y = 0
    · simp [he,(constants h).slope_nn]
    exact (div_le_iff₀ (norm_pos_iff.mpr he)).mpr (gField_lip h hk u f g t ω y)
  intro t ω y hy
  simp [divided,gField_off h k u f t ω hy,gField_off h k u g t ω hy]

theorem divided_drive (h : RootAux.Admissible a γ) (k : ℕ) (u : Paths.Field Ω)
    (f g : ScalarField Ω) (S : ℝ≥0) :
    drive freeHeat S (divided h k u f g) (f-g) =
      input S (gField h k u f) - input S (gField h k u g) := by
  funext t ω y
  simp only [drive,input,scalar,freeHeat,divided,Pi.sub_apply,Pi.div_apply,one_mul]
  by_cases he : f t ω y = g t ω y
  · simp [he,gField_eq]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr he),sub_smul]
  split <;> simp

theorem ratio_drive (h : RootAux.Admissible a γ) (hk : 0 < k) (u : Paths.Field Ω)
    (f : ScalarField Ω) (S : ℝ≥0) :
    drive freeHeat S (coeffRatio h k u f) f = input S (gField h k u f) := by
  funext t ω y
  simp only [input,drive,scalar,one_mul,(coeffRatio_spec h hk u f t ω y).2]

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem field_square (hf : Group16Stop.FieldL2 P F S f) :
    Theory10.Square P S univ f := by
  filter_upwards [hf.mem] with ω hw
  have he := ((Local20.Cap.embedding.memLp_map_measure_iff).mp
    (show MemLp (slice f ω) 2 ((Local20.Cap.box S univ).map Local20.Cap.embed) by
      rw [Local20.Cap.map_box];exact hw))
  simp only [Function.comp_def,Local20.Cap.embed,Prod.map_fst,Prod.map_snd,id_eq,
    slice,Real.toNNReal_coe] at he
  exact he

theorem jump_sub {A B : Input Ω} {X Y : ℝ≥0 → Ω → Conv.Space}
    (hx : Tail.Jump Conv.basis D A 0 S univ X) (hy : Tail.Jump Conv.basis D B 0 S univ Y) :
    Tail.Jump Conv.basis D (A-B) 0 S univ (X-Y) := by
  refine ⟨fun t => (hx.1 t).sub (hy.1 t),fun ω => (hx.2.1 ω).sub (hy.2.1 ω),fun i => ?_⟩
  have he := (hx.2.2 i).sub (hy.2.2 i)
  convert he using 1
  · funext z
    simp only [markedSlice,Pi.sub_apply,Tail.component,inner_sub_right]
    by_cases hz : z.2 ∈ (univ : Set Stable.Point) ∩ Prod.fst ⁻¹' Ioc 0 S
    · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz,sub_mul]
    rw [indicator_of_notMem hz,indicator_of_notMem hz,indicator_of_notMem hz,sub_self]
  funext t ω
  simp only [Pi.sub_apply,inner_sub_right]

end SHEUnified.TriHeat
end
