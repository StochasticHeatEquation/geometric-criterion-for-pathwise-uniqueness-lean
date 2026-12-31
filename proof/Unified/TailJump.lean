import Unified.TailLift
import Unified.TailProjected
import Unified.BridgeRestart
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open scoped InnerProductSpace
variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (b : HilbertBasis ι ℝ E) {r T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ → E}

open Unified.Stable
variable [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {D : MarkedPRM α P F} {S : Set Point} {M : ℝ≥0 → Ω → E}
  {G : Set Ω}

def Jump (D : MarkedPRM α P F) (H : ℝ≥0 → Ω → ℝ → E) (r T : ℝ≥0)
    (S : Set Point) (M : ℝ≥0 → Ω → E) : Prop :=
  Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
  ∀ i, Compensated D (markedSlice (fun ω s y => component b H i s ω y) r T S)
    (fun s ω => ⟪b i, M s ω⟫_ℝ)

theorem jump_exists (D : MarkedPRM α P F) (h : Pred F H)
    (hS : MeasurableSet S) (hf : ∀ᵐ ω ∂P, clock α.val r T H ω ≠ ∞) :
    ∃ M, Jump b D H r T S M := by
  have ha := zero_lt_one.trans α.property.1
  have hfin (i : ι) : ∀ᵐ ω ∂P, amplitudeClock α (fun ω s y => component b H i s ω y) r T ω < ∞ := by
    filter_upwards [hf] with ω hw
    rw [amplitudeClock_eq]
    exact (clock_mono ha.le (component_le b i) r T ω).trans_lt (lt_top_iff_ne_top.mpr hw)
  choose c hi had _ hc using fun i => D.exists_slice
    (H := fun ω s y => component b H i s ω y) (component_pred b h i) hS (hfin i)
  have hu : MeasurableSet[F r] (univ : Set Ω) := MeasurableSet.univ
  obtain ⟨M,hm,hc',he,_⟩ := lift_coords b h ha hf c had hc (finiteConstant_lt_top α).ne
    (L := fun ε => ENNReal.ofReal (ε^α.val)) (fun ε hε => (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos hε _)).ne')
    (fun u t ε hε => by simpa only [univ_inter,Measure.restrict_univ] using (projected_tail b h hi hS hu u t hε))
  refine ⟨M,hm,hc',fun i => ?_⟩
  exact (IsIntegral.congr_path (hi i).isIntegral (he.mono fun ω hw t => (hw i t).symm)).compensated
    (hi i).predictable (hi i).localCost

variable {b}

theorem Jump.zero (j : Jump b D H r T S M) : ∀ᵐ ω ∂P, ∀ s ≤ r, M s ω = 0 := by
  apply zero_of_coords b (c := fun i s ω => ⟪b i,M s ω⟫_ℝ) (ae_of_all _ fun _ _ _ => rfl)
  intro i
  let g := markedSlice (fun ω s y => component b H i s ω y) r T S
  have hh : (futureSet r univ).indicator g = g := by
    funext z
    by_cases hz : r < z.2.1
    · exact indicator_of_mem (show z ∈ futureSet r univ from ⟨hz,trivial⟩) _
    simp [g,futureSet,markedSlice,indicator,hz]
  have hx := (j.2.2 i).after r
  rw [hh] at hx
  filter_upwards [(j.2.2 i).unique hx] with ω hw s hs
  simpa only [min_eq_right hs,sub_self] using hw s

theorem Jump.tail (j : Jump b D H r T S M) (h : Pred F H)
    (hS : MeasurableSet S) (hG : MeasurableSet[F r] G) {l : ℝ} (hl : 0 < l) :
    P (G ∩ {ω | ENNReal.ofReal l < peak (size M) T ω}) ≤ finiteConstant α *
      ∫⁻ ω in G, min 1 (clock α.val r T H ω / ENNReal.ofReal (l^α.val)) ∂P := by
  apply transfer_prob b (c := fun i t ω => ⟪b i,M t ω⟫_ℝ) (ae_of_all _ fun _ _ _ => rfl) hl
  intro u
  refine (projected_tail b h j.2.2 hS hG u T hl).trans (mul_le_mul_right ?_ _)
  exact lintegral_mono fun ω => min_le_min le_rfl (ENNReal.div_le_div_right
    (clock_mono (zero_lt_one.trans α.property.1).le (project_le b u) r T ω) _)


theorem Jump.stable_clock_tail (j : Jump b D H r T S M) (h : Pred F H)
    (hS : MeasurableSet S) (hG : MeasurableSet[F r] G) {l : ℝ} (hl : 0 < l) :
    P (G ∩ {ω | ENNReal.ofReal l < maximum r T M ω}) ≤ finiteConstant α *
      ∫⁻ ω in G, min 1 (clock α.val r T H ω / ENNReal.ofReal (l^α.val)) ∂P := by
  refine (measure_mono_ae ?_).trans (j.tail h hS hG hl)
  filter_upwards [maximum_eq j.zero T] with ω hw
  simp [hw]

theorem Jump.moment (j : Jump b D H r T S M) (h : Pred F H)
    (hS : MeasurableSet S) (hG : MeasurableSet[F r] G) {q : ℝ} (hq : 1 ≤ q) (hqa : q < α.val) :
    (∫⁻ ω in G, maximum r T M ω ^ q ∂P) ≤
      ENNReal.ofReal (stableConst (finiteConstant α).toReal α.val q) *
        ∫⁻ ω in G, clock α.val r T H ω ^ (q/α.val) ∂P := by
  have hpow : (fun ω => maximum r T M ω ^ q) =ᵐ[P.restrict G] fun ω => peak (size M) T ω ^ q :=
    ae_restrict_of_ae ((maximum_eq j.zero T).pow_const q)
  rw [lintegral_congr_ae hpow]
  apply stable_tail hq hqa (peak_meas_cadlag j.1 j.2.1 T) (h.clock α.val r T)
  intro l hl
  rw [Measure.restrict_apply' (F.le _ _ hG),inter_comm,ENNReal.ofReal_toReal (finiteConstant_lt_top α).ne]
  exact j.tail h hS hG hl

theorem Jump.unique {N : ℝ≥0 → Ω → E} (j : Jump b D H r T S M) (k : Jump b D H r T S N) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  filter_upwards [ae_all_iff.mpr fun i => (j.2.2 i).unique (k.2.2 i)] with ω hw t
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i t

end Unified.Tail
