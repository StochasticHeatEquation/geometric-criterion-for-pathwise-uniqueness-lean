import Unified.Laplace30.Line34Cap

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open SHEClosed.Actual (amplitude)
variable {u : Paths.Field Ω} {X : Paths.Process Ω}

def real34 (u : Paths.Field Ω) : ScalarField Ω := fun t ω y => (u t ω y : ℝ)

omit m in
theorem amp34_real (b : Local16.Strong.Fixed δ.val) (ok : RootAux.Admissible δ.val γ)
    (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    amp34 b γ (real34 u) t ω y = (amplitude b.scheme γ u t ω y : ℝ) := by
  have h : 0 ≤ ((u t ω y:ℝ)+b.ξ)^γ-b.ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow b.pos.le
      (le_add_of_nonneg_left (NNReal.coe_nonneg _)) (gamma0 ok))
  by_cases hy : y ∈ b.A <;>
    simp [amp34,response,Couple.shifted,amplitude,Local16.Strong.Fixed.scheme,
      real34,hy,Real.coe_toNNReal _ h]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem physical_jump (ok : RootAux.Admissible δ.val γ)
    {Z : ℝ≥0 → Ω → Conv.Space}
    (hz : Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude b.scheme γ u)) 0 T univ Z) :
    Tail.Jump Conv.basis D (input T (amp34 b γ (real34 u))) 0 T univ Z := by
  refine ⟨hz.1,hz.2.1,fun i => ?_⟩
  convert hz.2.2 i using 1
  funext z
  by_cases ht : 0 < z.2.1 <;>
    simp [markedSlice,Set.indicator,Tail.component,SHEUnified.TriHeat.input,
      drive,scalar,freeHeat,Conv.integrand,amp34_real b ok,ht]

theorem physical_full (ok : RootAux.Admissible δ.val γ)
    (x : SchemePath (.marked D) b.scheme γ ν X u) (T : ℝ≥0) :
    Full D freeHeat T b.A (quot34 b γ (real34 u) 0) (real34 u) (sourceHeat Ω ν) := by
  have hu : PredictableField F (real34 u) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact NNReal.continuous_coe.measurable.comp x.data.predictable
  have hh (R : ℝ≥0) := Conv.RootPath.marked_mild (D:=D) (d:=b.scheme)
    (γ:=γ) (μ:=ν) (X:=X) (u:=u) ⟨x.data,x.equation⟩ R
  refine ⟨hu,field_square ⟨hu,?_⟩,fun R _ => ?_⟩
  · obtain ⟨Z,_,he⟩ := hh T
    filter_upwards [he] with ω hω
    have hq := hω.2.1.mono_measure (LinearInputs16.time_le T)
    refine hq.ae_eq ?_
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with z hz
    exact indicator_of_mem hz _
  obtain ⟨Z,hZ,he⟩ := hh R
  refine ⟨Z,univ_band D (drive_supp freeHeat (quot34_mul b ok hu (g:=0) measurable_const) R _) ?_,?_⟩
  · rw [quot34_zero]
    exact physical_jump ok hZ
  filter_upwards [he] with ω hω
  exact hω.2.2.2

/-- Comparison on absence of large marks in the original activity set,
with the full marked path on the original probability space. -/
theorem cap_agreement (ok : RootAux.Admissible δ.val γ) (hm : 0 < M)
    (hf : Capped D freeHeat T b.A M (quot34 b γ f 0) f (sourceHeat Ω ν))
    (hg : Full D freeHeat T b.A (quot34 b γ g 0) g (sourceHeat Ω ν)) :
    ∀ᵐ ω ∂P, ω ∈ absent D (upperBand δ T b.interval.measurableSet
      (b.bounded δ.property.2) hm) → ∀ᵐ z ∂box T univ, f z.1 ω z.2 = g z.1 ω z.2 := by
  let B := upperBand δ T b.interval.measurableSet (b.bounded δ.property.2) hm
  let Q := capMeasure D B
  have hac : P.restrict (absent D B) ≪ Q :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
  apply (ae_restrict_iff' (absent_meas D B)).mp
  apply hac.ae_le
  let c := quot34 b γ f g
  have hc := quot34_mul b ok hf.1 hg.1
  have hx := cap_under D b.interval.measurableSet (b.bounded δ.property.2) hm freeHeat
    (quot34_mul b ok hf.1 (g:=0) measurable_const) le_rfl hf
  have hy := full_under D b.interval.measurableSet (b.bounded δ.property.2) hm freeHeat
    (quot34_mul b ok hg.1 (g:=0) measurable_const) hg
  have hx' : Under D Q freeHeat T c (f-g) 0 := by
    refine ⟨pred_sub hx.1 hy.1,?_,fun R hR => ?_⟩
    · filter_upwards [hx.2.1,hy.2.1] with ω h₁ h₂
      exact h₁.sub h₂
    obtain ⟨X,hX,eX⟩ := hx.2.2 R hR
    obtain ⟨Y,hY,eY⟩ := hy.2.2 R hR
    rw [quot34_zero b γ f R] at hX
    rw [quot34_zero b γ g R] at hY
    refine ⟨X-Y,?_,?_⟩
    · rw [show c = quot34 b γ f g by rfl,quot34_drive]
      exact jump_sub hX hY
    filter_upwards [eX,eY] with ω ex ey
    have he := (Lp.coeFn_sub (X R ω) (Y R ω)).filter_mono (ae_mono (LinearInputs16.time_le R))
    filter_upwards [ex,ey,he] with z h₁ h₂ h₃
    change slice f ω z - slice g ω z = 0 + (X R ω - Y R ω : Conv.Space) z
    rw [h₁,h₂,h₃,Pi.sub_apply,zero_add,add_sub_add_left_eq_sub]
  have hy' : Under D Q freeHeat T c (0 : ScalarField Ω) 0 := by
    refine ⟨measurable_const,ae_of_all _ (fun _ => MemLp.zero),fun R hR => ?_⟩
    obtain ⟨X,hX,_⟩ := hx.2.2 R hR
    have hj := jump_sub hX hX
    rw [sub_self,sub_self] at hj
    refine ⟨0,?_,?_⟩
    · have hz : drive freeHeat R c (0 : ScalarField Ω) = 0 := by
        funext t ω y
        simp [drive]
      rwa [hz]
    filter_upwards with ω
    have he := (Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))).filter_mono
      (ae_mono (LinearInputs16.time_le R))
    filter_upwards [he] with z hz
    change (0:ℝ) = 0 + (0 : Conv.Space) z
    rw [hz,Pi.zero_apply,zero_add]
  filter_upwards [agree_under D b.interval.measurableSet (b.bounded δ.property.2) hm freeHeat hc hx' hy']
    with ω hw
  filter_upwards [hw] with z hz
  exact sub_eq_zero.mp hz


end Unified.Laplace30.DualOrder.Line34
end
