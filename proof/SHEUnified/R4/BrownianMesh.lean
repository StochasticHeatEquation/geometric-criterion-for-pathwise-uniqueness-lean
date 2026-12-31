import SHEUnified.R4.BrownianSums
import SHEUnified.R4.GridClock
import Unified.Theory12.Diagonal
import Mathlib.Probability.BrownianMotion.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Unified.Theory12
open scoped NNReal ENNReal
namespace SHEUnified.R4

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W H K M N : ℝ≥0 → Ω → ℝ}

/-- A real standard Brownian motion in the filtration of the solutions. -/
structure CellBrownian (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ) : Prop where
  standard : IsBrownianReal W P
  adapted : Adapted F W
  fresh : ∀ s t, s ≤ t → Indep (F s) (MeasurableSpace.comap (W t - W s) inferInstance) P

def meshHistory (F : Filtration ℝ≥0 m) (n : ℕ) : Filtration ℕ m where
  seq j := F (meshTime n j)
  mono' := fun _ _ hij => F.mono (mesh_mono n hij)
  le' j := F.le (meshTime n j)

def meshChange (W : ℝ≥0 → Ω → ℝ) (n j : ℕ) : Ω → ℝ :=
  W (meshTime n (j+1)) - W (meshTime n j)

def meshValues (H : ℝ≥0 → Ω → ℝ) (n j : ℕ) := H (meshTime n j)

theorem brownian_mesh_steps (hw : CellBrownian P F W) (n : ℕ) :
    FreshSteps P (meshHistory F n) (meshChange W n) (width n) := by
  have hm (j) := mesh_mono n (Nat.le_succ j)
  let v (j : ℕ) := nnDist (meshTime n (j+1) : ℝ) (meshTime n j : ℝ)
  have hv (j : ℕ) : (v j : ℝ) = width n := by
    rw [show (v j : ℝ) = dist (meshTime n (j+1) : ℝ) (meshTime n j : ℝ) from rfl,
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hm j))),mesh_step]
    ring
  have law (j : ℕ) : HasLaw (meshChange W n j) (gaussianReal 0 (v j)) P :=
    hw.standard.toIsPreBrownianReal.hasLaw_sub _ _
  refine ⟨?_,fun j => hw.fresh _ _ (hm j),fun j =>
    (law j).memLp (memLp_id_gaussianReal' _ (by norm_num)),?_,?_⟩
  · intro j
    have h₀ := (hw.adapted _).mono (F.mono (hm j)) le_rfl
    have h₁ := hw.adapted (meshTime n (j+1))
    let : MeasurableSpace Ω := F (meshTime n (j+1))
    exact h₁.sub h₀
  · intro j
    rw [(law j).integral_eq,integral_id_gaussianReal]
  · intro j
    have hsq : Measurable (fun x : ℝ => x^2) := by fun_prop
    refine ((law j).integral_comp hsq.aestronglyMeasurable).trans ?_
    simpa only [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal,
      sub_zero,hv] using (variance_fun_id_gaussianReal (μ := 0) (v := v j))

/-- Ordinary deterministic left endpoint sums on [0,t], including the
last partial interval. The integrator is the very same W in both sums. -/
def itoApprox (H W : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  leftSum (meshValues H n) (meshChange W n) (meshFloor n t) ω +
    H (meshTime n (meshFloor n t)) ω * (W t ω - W (meshTime n (meshFloor n t)) ω)

/-- The scalar Itô integral of a continuous adapted integrand, specified
by convergence in probability. No moment of the unstopped solution is imposed. -/
def IsBrownianIntegral (P : Measure Ω) (W H M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t, TendstoInMeasure P (fun n => itoApprox H W n t) atTop (M t)

def meshSum (H W : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) :=
  leftSum (meshValues H n) (meshChange W n) (meshFloor n t+1)

omit m in
theorem meshSum_limit {ω : Ω} {t : ℝ≥0} {u : ℝ} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hw : Continuous (fun s => W s ω)) (hh : Continuous (fun s => H s ω))
    (h : Tendsto (fun j => itoApprox H W (r j) t ω) atTop (𝓝 u)) :
    Tendsto (fun j => meshSum H W (r j) t ω) atTop (𝓝 u) := by
  have h₁ := ((hh.tendsto t).comp (mesh_limits t).1).comp hr
  have h₂ := ((hw.tendsto t).comp (mesh_limits t).2).comp hr
  have ht := h.add (h₁.mul (h₂.sub (tendsto_const_nhds (x := W t ω))))
  simp only [sub_self,mul_zero,add_zero] at ht
  refine ht.congr (fun j => ?_)
  simp only [Function.comp_apply,meshSum,itoApprox,leftSum,Finset.sum_range_succ,
    meshValues,meshChange,Pi.sub_apply]
  ring

/-- One subsequence for both integrals and every deterministic sampling
time. Continuous paths remove the two incomplete intervals. -/
theorem mesh_observations (hw : CellBrownian P F W)
    (hh : ∀ᵐ ω ∂P, Continuous (fun s => H s ω))
    (hk : ∀ᵐ ω ∂P, Continuous (fun s => K s ω))
    (hm : IsBrownianIntegral P W H M) (hn : IsBrownianIntegral P W K N) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P, ∀ i : ℕ,
      Tendsto (fun j => meshSum H W (r j) (denseSeq ℝ≥0 i) ω) atTop
        (𝓝 (M (denseSeq ℝ≥0 i) ω)) ∧
      Tendsto (fun j => meshSum K W (r j) (denseSeq ℝ≥0 i) ω) atTop
        (𝓝 (N (denseSeq ℝ≥0 i) ω)) := by
  let X (n : ℕ) (ω : Ω) (z : Bool × ℕ) :=
    if z.1 then itoApprox H W n (denseSeq ℝ≥0 z.2) ω
    else itoApprox K W n (denseSeq ℝ≥0 z.2) ω
  let Y (ω : Ω) (z : Bool × ℕ) :=
    if z.1 then M (denseSeq ℝ≥0 z.2) ω else N (denseSeq ℝ≥0 z.2) ω
  have hlim : ∀ z, TendstoInMeasure P (fun n ω => X n ω z) atTop (fun ω => Y ω z) := by
    rintro ⟨z,i⟩
    cases z
    · exact hn (denseSeq ℝ≥0 i)
    · exact hm (denseSeq ℝ≥0 i)
  obtain ⟨r,hr,he⟩ := countable_subseq (X := X) (Y := Y) hlim
  refine ⟨r,hr,?_⟩
  filter_upwards [hw.standard.cont,hh,hk,he] with ω hc hp hq ha i
  exact ⟨meshSum_limit hr.tendsto_atTop hc hp (ha (true,i)),
    meshSum_limit hr.tendsto_atTop hc hq (ha (false,i))⟩

end SHEUnified.R4
