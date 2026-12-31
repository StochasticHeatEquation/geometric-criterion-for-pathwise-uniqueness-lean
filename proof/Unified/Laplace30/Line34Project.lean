import Unified.Laplace30.Line34Differentiate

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
set_option maxHeartbeats 150000
set_option maxRecDepth 1500
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}


def w34 (x : Conv.Space) (T : ℝ≥0) (z : ℝ × ℝ) : ℝ :=
  ⟪x,Conv.atom T z.1.toNNReal z.2⟫

theorem pair_meas34 : Measurable (fun z : ℝ × ℝ => (z.1.toNNReal,z.2)) :=
  (measurable_fst.real_toNNReal).prodMk measurable_snd

theorem inner_meas34 (x : Conv.Space) : Measurable (fun v : Conv.Space => ⟪x,v⟫) :=
  (continuous_const.inner continuous_id).measurable

theorem atom_meas34 (T : ℝ≥0) : Measurable (fun z : ℝ × ℝ => Conv.atom T z.1.toNNReal z.2) := by
  simpa only [Function.comp_def, Function.uncurry] using (Conv.measurable_atom T).comp pair_meas34

theorem w34_meas (x : Conv.Space) (T : ℝ≥0) : Measurable (w34 x T) := by
  unfold w34
  simpa only [Function.comp_def] using (inner_meas34 x).comp (atom_meas34 T)

def project (x : Conv.Space) (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (T : ℝ≥0) (f : ScalarField Ω) : ScalarField Ω :=
  whiteWeight (w34 x T) (DC30.coef T b.A b.ξ γ id f)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem project_pred (x : Conv.Space) (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (T : ℝ≥0) (p : PredictableField F f) :
    PredictableField F (project x b γ T f) :=
  white_pred (w34_meas x T) (coef_pred b.interval.convex measurable_id p)

theorem atom_late {t : ℝ≥0} (h : T ≤ t) (y : ℝ) : Conv.atom T t y = 0 := by
  apply Lp.ext
  filter_upwards [Conv.atom_ae T t y] with q hq
  have he : ¬ ((t:ℝ) < q.1 ∧ q.1 < T) := fun a =>
    (not_lt_of_ge (NNReal.coe_le_coe.mpr h)) (a.1.trans a.2)
  simp [hq,he]

omit m in
theorem project_drive (x : Conv.Space) (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (T : ℝ≥0) (f : ScalarField Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    project x b γ T f t ω y = ⟪x,drive freeHeat T (quot34 b γ f 0) f t ω y⟫ := by
  rw [quot34_zero]
  by_cases ht : (t:ℝ) ∈ Ioo 0 (T:ℝ)
  · have h : 0 < t := by exact_mod_cast ht.1
    simp [project,w34,whiteWeight,DC30.coef,window,ht,SHEUnified.TriHeat.input,drive,scalar,h,
      freeHeat,real_inner_smul_right,amp34,response,mul_comm]
  by_cases h : 0 < t
  · have hl : T ≤ t := le_of_not_gt fun a => ht ⟨by exact_mod_cast h,by exact_mod_cast a⟩
    simp [project,w34,whiteWeight,SHEUnified.TriHeat.input,drive,h,freeHeat,atom_late hl]
  simp [project,w34,whiteWeight,DC30.coef,window,ht,SHEUnified.TriHeat.input,drive,h,
    response,Couple.shifted,Set.indicator]

omit m in
theorem project_lim (x : Conv.Space) (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (T : ℝ≥0) (f : ScalarField Ω) : limited T b.A (project x b γ T f) := by
  intro t ω y hq
  by_cases ht : (t:ℝ) ∈ Ioo 0 (T:ℝ)
  · have h : t ∈ Ioc 0 T := ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2.le⟩
    have hy : y ∉ b.A := fun e => hq ⟨h,e⟩
    simp [project,w34,whiteWeight,DC30.coef,response,Couple.shifted,Set.indicator,hy]
  simp [project,w34,whiteWeight,DC30.coef,window,response,Couple.shifted,Set.indicator,ht]

omit m in
theorem project_marks (x : Conv.Space) (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (T : ℝ≥0) (f : ScalarField Ω) (M : ℝ) :
    markedSlice (fun ω s y => ⟪x,drive freeHeat T (quot34 b γ f 0) f s ω y⟫)
      0 T (bandSet b.A (Ioc 0 M)) = markPart T b.A (Ioc 0 M) (vecTest (project x b γ T f)) := by
  funext z
  have hs : bandSet b.A (Ioc 0 M) ∩ Prod.fst ⁻¹' Ioc 0 T =
      Ioc 0 T ×ˢ b.A ×ˢ Ioc 0 M := by ext p; exact and_comm
  rw [markedSlice,hs,markPart]
  by_cases h : z.2 ∈ Ioc 0 T ×ˢ b.A ×ˢ Ioc 0 M
  · rw [indicator_of_mem h,indicator_of_mem h,max_eq_left h.2.2.1.le,vecTest,project_drive,mul_comm]
  rw [indicator_of_notMem h,indicator_of_notMem h]

/-- The same signed compensator as in the line scheme, projected before the limit. -/
theorem project_read (ok : RootAux.Admissible δ.val γ) (hC : StripsFor b ok T C)
    (hm : 0 < M) (hf : Capped D freeHeat T b.A M (quot34 b γ f 0) f (sourceHeat Ω ν))
    {Z : ℝ≥0 → Ω → Conv.Space}
    (hZ : Tail.Jump Conv.basis D (drive freeHeat T (quot34 b γ f 0) f) 0 T
      (bandSet b.A (Ioc 0 M)) Z) (x : Conv.Space)
    (hi : MemLp (Theory12.plain (project x b γ T f)) 2 (baseMeasure P)) :
    Read D C hm (fun ω => ⟪x,Z T ω -
      vectorDrift δ T b.A M (drive freeHeat T (quot34 b γ f 0) f) ω⟫) (project x b γ T f) := by
  have hc := quot34_mul b ok hf.1 (g:=0) measurable_const
  have hu := b.interval.measurableSet
  have hb := b.bounded δ.property.2
  have hi' := drive_mem hu freeHeat hc hf.1 hf.2.1 le_rfl
  have hp := project_pred x b γ T hf.1
  have hj := hZ.scalarize (drive_pred freeHeat hc hf.1 T)
    (show MeasurableSet (bandSet b.A (Ioc 0 M)) from measurable_snd (hu.prod measurableSet_Ioc))
    (jump_clock hu hb δ (drive_supp freeHeat hc T f) hi') x
  rw [project_marks] at hj
  have hr := read_sub hu hm hC.1 hC.2.1 hp hi (project_lim x b γ T f) hj
  refine ⟨hp,hi,?_⟩
  let : IsFiniteMeasure (timeSpace.restrict (Ioc 0 T ×ˢ b.A)) := finite_box hb T
  filter_upwards [hr,hi'] with ω he hw
  unfold Theory10.box at hw
  rw [← he,inner_sub_right,vectorDrift,real_inner_smul_right,tailDrift,
    ← integral_inner (𝕜:=ℝ) (hw.integrable (by norm_num)) x]
  exact congrArg (fun r => ⟪x,Z T ω⟫ - (∫ z in Ioi M, z ∂marks δ) * r)
    (integral_congr_ae (Eventually.of_forall fun q =>
      (project_drive x b γ T f q.1 ω q.2).symm))

end Unified.Laplace30.DualOrder.Line34
end
