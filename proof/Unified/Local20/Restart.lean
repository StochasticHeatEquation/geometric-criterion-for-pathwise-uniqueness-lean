import Unified.Local20.RestartInputs
import Unified.Local20.Unweight

/-! A weighted Hilbert mild identity from the project's original weak
equations at a finite stop. No new probability law and no independent
copy of either driver. This does not evaluate an L² class at time one. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {M : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}
    {H : Ω → Field} {γ : ℝ} {a : ℝ}

theorem restrict_clock (ha : 0 ≤ a) (h : ∀ᵐ ω ∂P, Tail.clock a 0 1 (rawDriver H) ω ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock a 0 1 (driver H) ω ≠ ∞ := by
  have hn : ‖restrictHeat‖ ≤ 1 := by
    unfold restrictHeat
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  filter_upwards [h] with ω hw
  refine ne_top_of_le_ne_top hw (Tail.clock_mono ha (fun s w y => ?_) 0 1 ω)
  rw [← restrict_driver]
  exact (restrictHeat.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

def start (ξ : Ω → FiniteMeasure ℝ) (ω : Ω) := restrictHeat (Conv.init 1 (ξ ω))

theorem weighted_represents (hr : ∀ᵐ ω ∂P, Conv.Represents 1 (ξ ω) u M ω)
    (he : ∀ᵐ ω ∂P, ∀ t, restrictHeat (M t ω) = L t ω) :
    Mild P (start ξ) L (lifted u) := by
  filter_upwards [hr,he] with ω hw hj
  have hh : lifted u ω =ᵐ[slab] fun p => HeatStart.evolve (ξ ω) p.1 p.2 + (M 1 ω) p := by
    rw [slab_eq]
    simpa only [Clock.spaceTime,NNReal.coe_one] using! hw.2.2
  rw [start,← hj 1,← map_add]
  filter_upwards [restrictHeat_ae (Conv.init 1 (ξ ω) + M 1 ω),hh,init_slab (ξ ω),
    ae_mono slab_le (Lp.coeFn_add (Conv.init 1 (ξ ω)) (M 1 ω))] with p hq hp hξ hsum
  rw [hq]
  change weight p * (Conv.init 1 (ξ ω) + M 1 ω : Conv.Space) p = weight p * lifted u ω p
  rw [hsum,Pi.add_apply,hξ,hp]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {μ : FiniteMeasure ℝ} {τ : Ω → ℝ≥0}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

private theorem raw_walsh {J : ℝ≥0 → Ω → ℝ → Conv.Space} {h : Tail.Pred F J}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 J ω ≠ ∞}
    (p : Tail.Pred F (readField H)) (eq : J = rawDriver H)
    (j : Tail.Walsh W Conv.basis h hf M) :
    ∃ hf', Tail.Walsh (r := 0) (T := 1) W Conv.basis (raw_pred p) hf' M := by
  subst J
  exact ⟨hf,j⟩

set_option maxHeartbeats 500000 in
theorem white_restart (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (h : Gaussian.Solution W γ μ X u) :
    ∃ L hf, Tail.Walsh (r := 0) (T := 1) (Shift.randomWhite W hτ) e
      (driver_pred (amplitude_pred (Shift.field hτ h.paths.predictable) γ)) hf L ∧
      Mild P (start (Shift.state τ X)) L (lifted (Shift.density τ u)) := by
  obtain ⟨M,j,hr⟩ := Shift.white_mild_at_stop hτ h 1
  have p := amplitude_pred (Shift.field hτ h.paths.predictable) γ
  obtain ⟨hf,j'⟩ := raw_walsh p (raw_amplitude γ (Shift.density τ u)) j
  have hg := restrict_clock (by norm_num) hf
  obtain ⟨L,k⟩ := Tail.walsh_exists e (Shift.randomWhite W hτ) (driver_pred p) hg
  exact ⟨L,hg,k,weighted_represents hr (walsh_commute (p := p) j' k)⟩

theorem jump_restart (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (h : Stable.LocalSolution D γ μ X u) :
    ∃ L, Tail.Jump e (Shift.randomPRM D hτ) (driver (amplitude γ (Shift.density τ u)))
      0 1 univ L ∧ Mild P (start (Shift.state τ X)) L (lifted (Shift.density τ u)) ∧
      (∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver (amplitude γ (Shift.density τ u))) ω ≠ ∞) := by
  obtain ⟨M,j,hr⟩ := Shift.jump_mild_at_stop hτ h 1
  have p := amplitude_pred (Shift.field hτ h.paths.predictable) γ
  have hf := ((Shift.jump_of_solution h).restart hτ).conv_clock 1
  rw [raw_amplitude] at j hf
  have hg := restrict_clock (zero_lt_one.trans α.property.1).le hf
  obtain ⟨L,k⟩ := Tail.jump_exists e (Shift.randomPRM D hτ) (driver_pred p) MeasurableSet.univ hg
  exact ⟨L,k,weighted_represents hr (jump_commute p hf hg j k),hg⟩

end Unified.Local20

#check Unified.Local20.white_restart
#check Unified.Local20.jump_restart
#print axioms Unified.Local20.white_restart
#print axioms Unified.Local20.jump_restart
