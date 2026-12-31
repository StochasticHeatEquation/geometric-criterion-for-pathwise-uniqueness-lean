import CellCap
import CellScore

/-! From the original full equation to add-one order on the same measured
input. Both approximations are internal, with no limit or ordering hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory11 Unified.Shift SHEClosed.Actual.Tight
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {S : Finset ℤ} {α : Index} {a b v : ℝ≥0} {ν ρ : Measure Point}

theorem restrict_shift_zero (N : MarkedPRM α P F) (ω : Ω) (u : ℝ≥0) :
    (shiftedMeasure N 0 ω).restrict {q : Point | q.1 ∈ Ioc 0 u} =
      (N.N ω).restrict {q : Point | q.1 ∈ Ioc 0 u} := by
  have e : Unified.Shift.translate 0 = (fun p : Point => p) := by
    funext p
    simp [Unified.Shift.translate]
  rw [shiftedMeasure,e,Measure.comap_id]
  exact Measure.restrict_restrict_of_subset (fun _ h => h.1)

variable (M : Model S) (α : Index) (x : State S)

def flowGood (u : ℝ≥0) : Set (Measure Point) :=
  {ν | ∀ n, ν ∈ capGood (schemes M α ⌈u⌉₊ n) x u} ∩
    {ν | Tendsto (fun n => capMap (schemes M α ⌈u⌉₊ n) (x,ν) u)
      atTop (𝓝 (flowMap M α (x,ν) u))}

theorem flowGood_meas (u : ℝ≥0) : MeasurableSet (flowGood M α x u) := by
  apply MeasurableSet.inter
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => capGood_meas _ _ _
  · exact measurable_limit (fun n =>
      (((measurable_pi_apply u).comp (capMap_measurable (schemes M α ⌈u⌉₊ n))).comp
        (measurable_const.prodMk measurable_id)))
      (((measurable_pi_apply u).comp (flowMap_measurable M α)).comp
        (measurable_const.prodMk measurable_id))

theorem flowGood_mono (h : ν ≤ ρ)
    (hν : ν ∈ flowGood M α x v) (hρ : ρ ∈ flowGood M α x v) :
    flowMap M α (x,ν) v ≤ flowMap M α (x,ρ) v := by
  apply le_of_tendsto_of_tendsto hν.2 hρ.2
  exact Eventually.of_forall (fun n =>
    capGood_mono _ x (Nat.le_ceil v) h (hν.1 n) (hρ.1 n))

variable {α} (N : MarkedPRM α P F)

theorem read_zero {X : Ω → Unified.Theory11.Path S}
    (hx : Forever M N (fun _ => 0) (fun _ => x) X) :
    ∀ᵐ ω ∂P, ∀ u, X ω u = flowMap M α (x,N.N ω) u := by
  filter_upwards [forever_reader (isStoppingTime_const F 0) hx] with ω hw u
  have h := hw u
  rw [zero_add] at h
  exact h.trans (flowMap_causal M α x (restrict_shift_zero N ω u) (mem_Iic.mpr le_rfl))

theorem flowGood_full (u : ℝ≥0) : ∀ᵐ ω ∂P, N.N ω ∈ flowGood M α x u := by
  obtain ⟨X,hx⟩ := forever_exists (τ:=fun _ : Ω => 0) (isStoppingTime_const F 0)
    N M (a:=fun _ => x) measurable_const
  filter_upwards [ae_all_iff.mpr fun n =>
    capGood_full (schemes M α ⌈u⌉₊ n) x N (Nat.le_ceil u),read_zero M x N hx,
    eventual_cap (isStoppingTime_const F 0) (hx ⌈u⌉₊)] with ω hg hr he
  refine ⟨hg,?_⟩
  change Tendsto _ atTop (𝓝 (flowMap M α (x,N.N ω) u))
  rw [← hr u]
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  have h := hn u (Nat.le_ceil u)
  rw [zero_add] at h
  exact h.trans (capMap_causal _ x (restrict_shift_zero N ω u) (mem_Iic.mpr le_rfl))

theorem add_one_order (u : ℝ≥0) :
    ∀ᵐ p ∂intensity α, ∀ᵐ ω ∂P,
      flowMap M α (x,N.N ω) u ≤ flowMap M α (x,N.N ω + Measure.dirac p) u := by
  have hg := flowGood_full M x N u
  have he := Insertion.insertion_ae_all N (G := fun ν => ν ∈ flowGood M α x u)
    (flowGood_meas M α x u) hg
  filter_upwards [he] with p hp
  filter_upwards [hg,hp] with ω h₀ h₁
  exact flowGood_mono M α x (Measure.le_add_right le_rfl) h₀ h₁

/-- Stable branch for the actual given Forever process, at any finite time.
No assumption about the result of inserting points or about cutoff limits. -/
theorem cell_noise_sign_prm (i : S) (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    (hd : Measurable[aug P (MeasurableSpace.comap (oldMarks a ∘ N.N) inferInstance)] D)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ y, ‖Ψ y‖ ≤ K)
    {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (Unified.Local16.driver (fun _ => amplitude M i a b)) I)
    {X : Ω → Unified.Theory11.Path S}
    (hx : Forever M N (fun _ => 0) (fun _ => x) X) :
    (∫ ω, D ω * I b ω * Ψ (X ω v) ∂P) ≤ 0 := by
  refine stable_cell_sign M i hab hbv hc hD hΨ hdec hb N hd hi
    (Y:=fun ν => flowMap M α (x,ν) v) (U:=fun t ω => X ω t)
    (((measurable_pi_apply v).comp (flowMap_measurable M α)).comp
      (measurable_const.prodMk measurable_id))
    ((read_zero M x N hx).mono fun ω h => h v) ?_
  filter_upwards [add_one_order M x N v] with p hp _ _ _ using hp

end DotCM.Cells
#check @DotCM.Cells.cell_noise_sign_prm
#print axioms DotCM.Cells.add_one_order
#print axioms DotCM.Cells.cell_noise_sign_prm
