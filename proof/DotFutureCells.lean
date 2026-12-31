import DotFutureGrid

/-! Every recorded read is explicitly clipped to (r,T]. Earlier cells
are used only for computing predictable coefficients. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace DotIntegrals.Future
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {C : Set Ω} {p : Ω → Ω}
open SHEClosed.Actual.Limit
open DotIntegrals.Recorded
variable {U : Ω → Plane → ℝ} {K N m' : ℕ}
variable [IsProbabilityMeasure P] {W : WhiteNoise P F}

def SameWhite (W : WhiteNoise P F) (r T : ℝ≥0) (C : Set Ω) (p : Ω → Ω) : Prop :=
  ∀ (s t : ℝ≥0), r ≤ s → s ≤ t → t ≤ T → ∀ A : SpatialCell,
    ∀ᵐ ω ∂P, ω ∈ C → W.value (A.rectangle s t) ω = W.value (A.rectangle s t) (p ω)

def leftEdge (r : ℝ≥0) (j : ℕ) (c : Node) := max r (start j c)
def rightEdge (T : ℝ≥0) (j : ℕ) (c : Node) := min T (stop j c)

def clippedTerm (W : WhiteNoise P F) (r T : ℝ≥0) (K j : ℕ) (U : Ω → Plane → ℝ)
    (c : Node) (ω : Ω) :=
  if leftEdge r j c ≤ rightEdge T j c then Real.sqrt 2 *
    blockIntegral W (cell j c) (leftEdge r j c) (rightEdge T j c)
      (fun x => coeff j c (trim K (U x))) ω
  else 0

def finiteRead (W : WhiteNoise P F) (r T : ℝ≥0) (N K j : ℕ) (U : Ω → Plane → ℝ)
    (ω : Ω) := ∑ c ∈ grid N K j, clippedTerm W r T K j U c ω

theorem clipped_cells (W : WhiteNoise P F)
    (hp : PredictableField F (sample U)) (r T : ℝ≥0) (N K j : ℕ) :
    Evaluates W T (sample (stepOn r T N K j U)) (finiteRead W r T N K j U) := by
  let η := fun c ω => coeff j c (trim K (U ω))
  let f := fun c => (cell j c).field (leftEdge r j c) (rightEdge T j c) (η c)
  have he : sample (stepOn r T N K j U) = ∑ c ∈ grid N K j, f c := by
    funext s ω x
    have hz : ((s:ℝ),x) ∈ Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ) ↔ s ∈ Ioc r T := by
      simp only [mem_preimage,mem_Ioc,NNReal.coe_lt_coe,NNReal.coe_le_coe]
    simp only [sample,stepOn,restrictPlane,approx,simple,Finset.sum_apply]
    by_cases hs : s ∈ Ioc r T
    · rw [indicator_of_mem (hz.mpr hs)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hi : s ∈ Ioc (leftEdge r j c) (rightEdge T j c) ↔
          s ∈ Ioc (start j c) (stop j c) := by
        simp [leftEdge,rightEdge,mem_Ioc,max_lt_iff,le_min_iff,hs.1,hs.2]
      by_cases h1 : s ∈ Ioc (start j c) (stop j c) <;>
        by_cases h2 : x ∈ (cell j c).carrier <;>
          simp [tile_eq (fits hc).1,h1,h2,f,SpatialCell.field,hi,η]
    · rw [indicator_of_notMem (mt hz.mp hs)]
      symm
      apply Finset.sum_eq_zero
      intro c _
      have hn : s ∉ Ioc (leftEdge r j c) (rightEdge T j c) :=
        fun h => hs ⟨lt_of_le_of_lt (le_max_left ..) h.1,h.2.trans (min_le_left ..)⟩
      simp [f,SpatialCell.field,hn]
  have hy : finiteRead W r T N K j U = ∑ c ∈ grid N K j, clippedTerm W r T K j U c := by
    funext ω
    simp only [finiteRead,Finset.sum_apply]
  rw [he,hy]
  apply evaluates_sum
  intro c hc
  by_cases h : leftEdge r j c ≤ rightEdge T j c
  · have hm : Measurable[F (leftEdge r j c)] (η c) :=
      (past_trim hp K (fits hc).1 j).mono (F.mono (le_max_right ..)) le_rfl
    have hi : MemLp (η c) 2 P :=
      MemLp.of_bound (hm.mono (F.le _) le_rfl).aestronglyMeasurable (K:ℝ)
        (ae_of_all _ fun ω => past_bound (trim_bound K (U ω)) _ _)
    have hread : clippedTerm W r T K j U c = fun ω => Real.sqrt 2 *
        blockIntegral W (cell j c) (leftEdge r j c) (rightEdge T j c) (η c) ω := by
      funext ω
      rw [clippedTerm,if_pos h]
    rw [hread]
    exact eval_cell W _ h (min_le_left ..) hm hi
  · have hf : f c = 0 := by
      funext s ω x
      have hn : s ∉ Ioc (leftEdge r j c) (rightEdge T j c) :=
        fun hx => h (hx.1.le.trans hx.2)
      simp [f,SpatialCell.field,hn]
    have hread : clippedTerm W r T K j U c = 0 := by funext ω; simp [clippedTerm,h]
    rw [hf,hread]
    exact eval_zero W T

/-- A pointwise identity on C, with no evaluation of a law-space
representative at the random noise. -/
theorem read_pull (noise : SameWhite W r T C p) (N K j : ℕ) {V : Ω → Plane → ℝ}
    (he : ∀ ω, ω ∈ C → V ω = U (p ω)) (hz : ∀ ω, ω ∉ C → V ω = 0) :
    ∀ᵐ ω ∂P, finiteRead W r T N K j V ω =
      C.indicator (finiteRead W r T N K j U ∘ p) ω := by
  have hh (c : Node) : ∀ᵐ ω ∂P, clippedTerm W r T K j V c ω =
      C.indicator (clippedTerm W r T K j U c ∘ p) ω := by
    by_cases ht : leftEdge r j c ≤ rightEdge T j c
    · filter_upwards [noise _ _ (le_max_left ..) ht (min_le_left ..) (cell j c)] with ω hw
      by_cases h : ω ∈ C
      · simp only [indicator_of_mem h,Function.comp_apply,clippedTerm,if_pos ht,blockIntegral,he ω h]
        exact congrArg (fun x : ℝ => Real.sqrt 2 * (coeff j c (trim K (U (p ω))) * x)) (hw h)
      · have h0 : trim K (V ω) = 0 := by
          funext z
          rw [hz ω h]
          by_cases h' : z.2 ∈ span K <;>
            simp [trim,cap,h',max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) K)),
              min_eq_right (Nat.cast_nonneg (α:=ℝ) K)]
        simp [clippedTerm,ht,blockIntegral,h0,coeff,setAverage_eq,h]
    · filter_upwards with ω
      by_cases h : ω ∈ C <;> simp [clippedTerm,h,ht]
  filter_upwards [ae_all_iff.mpr hh] with ω hw
  by_cases h : ω ∈ C <;> simp [finiteRead,hw,h]

variable [F.IsComplete P] [F.IsRightContinuous]
theorem finiteRead_error (W : WhiteNoise P F) (hN : T ≤ N)
    (hu : Measurable (fun p : Ω × Plane => U p.1 p.2))
    (hp : PredictableField F (sample U)) (hl : LocallySquareIntegrable P (sample U))
    (hs : ∀ ω, restrictPlane r T (U ω) = U ω)
    {ε : ℝ} (he : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ K in atTop, ∀ᶠ j in atTop, P {ω |
      ε < |Real.sqrt 2 * localIntegral W hp hl T ω - finiteRead W r T N K j U ω|} ≤ η := by
  obtain ⟨d,hd,h1,hb⟩ := white_small he hη
  filter_upwards [step_small hN hu hp hl hs hd] with K hK
  filter_upwards [hK] with j hj
  exact (white_risk W (f:=U) (u:=stepOn r T N K j U)
    (fun ω => hu.comp (measurable_prodMk_left (x:=ω)))
    (fun ω => (simple_meas ..).indicator (measurable_fst measurableSet_Ioc))
    hp hl (clipped_cells W hp r T N K j) h1 hj he).trans hb

end DotIntegrals.Future
end
