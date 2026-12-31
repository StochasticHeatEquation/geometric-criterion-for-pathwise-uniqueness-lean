import Unified.Theory11.FlowMap
import Unified.RenewFinite

/-! Continuation at almost surely finite stopping times. All path statements
use the given clock. The representative only enters the measurable sampling
operation and the reduction to the finite-clock flow theorem. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable Unified.Shift
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {a b : Ω → State D} {τ σ : Ω → WithTop ℝ≥0}

/-- The solution condition does not prescribe a value at infinity. Increments
start strictly after the left endpoint and include the right endpoint. -/
structure Beyond (P : Model D) (N : MarkedPRM α μ F) (τ : Ω → WithTop ℝ≥0)
    (a : Ω → State D) (X : Ω → Path D) : Prop where
  adapted : Adapted F (fun t ω => X ω t)
  paths : ∀ ω, IsCadlag (X ω)
  start : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, τ ω = ↑s → X ω s = a ω
  equation : ∀ i : ↥D, ∃ I, Compensated N (whole P i X) I ∧ Adapted F I ∧
    (∀ ω, IsCadlag (fun t => I t ω)) ∧
    ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, τ ω ≤ ↑s → s ≤ t →
      X ω t i = X ω s i + (∫ v in Ioc s t, heat P (X ω v) i ∂clock) + (I t ω - I s ω)

/-- The representative need not respect inequalities on the exceptional set. -/
theorem Beyond.restrict (hx : Beyond P N τ a X) (hle : ∀ᵐ ω ∂μ, τ ω ≤ σ ω) :
    Beyond P N σ (fun ω => X ω (finiteVersion σ ω)) X := by
  refine ⟨hx.adapted,hx.paths,ae_of_all _ ?_,?_⟩
  · intro ω s hs
    rw [finiteVersion,hs]
    rfl
  intro i
  obtain ⟨I,hi,ha,hc,he⟩ := hx.equation i
  refine ⟨I,hi,ha,hc,?_⟩
  filter_upwards [hle,he] with ω hw hv s t hs ht using hv s t (hw.trans hs) ht

theorem Beyond.sample_eq (hx : Beyond P N τ a X) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    (fun ω => X ω (finiteVersion τ ω)) =ᵐ[μ] a := by
  filter_upwards [finiteVersion_ae hf,hx.start] with ω hw hs using hs _ hw.symm

theorem Beyond.toFinite (hx : Beyond P N τ a X) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    Forever P N (finiteVersion τ) (fun ω => X ω (finiteVersion τ ω)) X := by
  intro T
  refine ⟨hx.adapted,hx.paths,fun _ => rfl,pre_predictable hx.adapted hx.paths,?_⟩
  intro i
  obtain ⟨I,hi,ha,hc,he⟩ := hx.equation i
  refine ⟨I,hi,ha,hc,?_⟩
  filter_upwards [finiteVersion_ae hf,he] with ω hw hv t ht
  exact ⟨heat_int P i (hx.paths ω) _ _,hv _ _ hw.symm.le ht.1⟩

variable [F.IsComplete μ]

theorem beyond_of_finite (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hx : Forever P N (finiteVersion τ) a X) : Beyond P N τ a X := by
  refine ⟨(hx 0).adapted,(hx 0).paths,ae_of_all _ ?_,?_⟩
  · intro ω s hs
    have h := (hx 0).start ω
    rw [finiteVersion,hs] at h
    exact h
  intro i
  obtain ⟨I,hi,ha,hc,he⟩ := forever_increments hx i
  refine ⟨I,hi,ha,hc,?_⟩
  filter_upwards [finiteVersion_ae hf,he] with ω hw hv s t hs ht
  exact hv s t (WithTop.coe_le_coe.mp (hw.trans_le hs)) ht

theorem Beyond.sample_meas (hx : Beyond P N τ a X) (hσ : IsStoppingTime F σ)
    (hf : ∀ᵐ ω ∂μ, σ ω ≠ ⊤) :
    Measurable[hσ.measurableSpace] (fun ω => X ω (finiteVersion σ ω)) := by
  rw [finiteVersion_space hσ hf]
  exact sample_vector (finiteVersion_stop hσ hf) hx.adapted hx.paths

variable [F.IsRightContinuous]

theorem Beyond.order (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t : ℝ≥0, τ ω ≤ ↑t →
      X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
  filter_upwards [finiteVersion_ae hf,hx.sample_eq hf,hy.sample_eq hf,
    forever_order (finiteVersion_stop hτ hf) (hx.toFinite hf) (hy.toFinite hf)]
      with ω hw hu hv he hab t ht
  rw [hu,hv] at he
  exact he hab t (WithTop.coe_le_coe.mp (hw.trans_le ht))

theorem Beyond.unique (hx : Beyond P N τ a X) (hy : Beyond P N τ a Y)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, τ ω ≤ ↑t → X ω t = Y ω t := by
  filter_upwards [hx.order hy hτ hf,hy.order hx hτ hf] with ω hu hv t ht
  exact le_antisymm (hu le_rfl t ht).1 (hv le_rfl t ht).1

theorem Beyond.reader (hx : Beyond P N τ a X)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, τ ω = ↑s → ∀ u,
      X ω (s+u) = flowMap P α (a ω,shiftedMeasure N s ω) u := by
  filter_upwards [finiteVersion_ae hf,hx.sample_eq hf,
    forever_reader (finiteVersion_stop hτ hf) (hx.toFinite hf)] with ω hw ha he s hs u
  have hs' : finiteVersion τ ω = s := WithTop.coe_injective (hw.trans hs)
  rw [ha,hs'] at he
  exact he u

/-- Adaptedness with respect to the actual translated stopped sigma algebras. -/
theorem Beyond.adapted_reader (hx : Beyond P N τ a X)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) (u : ℝ≥0) :
    Measurable[(finiteVersion_add_stop hτ hf u).measurableSpace]
      (fun ω => flowMap P α (a ω,shiftedMeasure N (finiteVersion τ ω) ω) u) := by
  rw [finiteVersion_add_space hτ hf u]
  intro B hB
  have hm := flowMap_adapted (finiteVersion_stop hτ hf) (hx.toFinite hf) u
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := μ) (i := u)
    (𝓕 := filtration (finiteVersion_stop hτ hf)) (hm hB)
  filter_upwards [hx.sample_eq hf] with ω hw
  simp only [mem_preimage,hw]

/-- Existence for the original stopped sigma algebra, including unbounded
finite initial vectors. The competing solutions need only start correctly a.s. -/
theorem strong_continuation_ae (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (N : MarkedPRM α μ F) (P : Model D) (ha : Measurable[hτ.measurableSpace] a) :
    ∃ X, Beyond P N τ a X ∧
      (∀ᵐ ω ∂μ, ∀ s : ℝ≥0, τ ω = ↑s → ∀ u,
        X ω (s+u) = flowMap P α (a ω,shiftedMeasure N s ω) u) ∧
      (∀ u, Measurable[(finiteVersion_add_stop hτ hf u).measurableSpace]
        (fun ω => flowMap P α (a ω,shiftedMeasure N (finiteVersion τ ω) ω) u)) ∧
      (∀ Y, Beyond P N τ a Y → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, τ ω ≤ ↑t → X ω t = Y ω t) ∧
      ∀ b Y, Beyond P N τ b Y → ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t : ℝ≥0, τ ω ≤ ↑t →
        X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
  rw [finiteVersion_space hτ hf] at ha
  obtain ⟨X,h⟩ := forever_exists (finiteVersion_stop hτ hf) N P ha
  have hx := beyond_of_finite hf h
  exact ⟨X,hx,hx.reader hτ hf,hx.adapted_reader hτ hf,
    fun _ hy => hx.unique hy hτ hf,fun _ _ hy => hx.order hy hτ hf⟩

/-- Any fresh continuation at the observed state agrees on the entire future. -/
theorem Beyond.restart (hx : Beyond P N τ a X)
    (hσ : IsStoppingTime F σ) (hf : ∀ᵐ ω ∂μ, σ ω ≠ ⊤) (hle : ∀ᵐ ω ∂μ, τ ω ≤ σ ω) :
    ∃ Y, Beyond P N σ (fun ω => X ω (finiteVersion σ ω)) Y ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, σ ω ≤ ↑t → X ω t = Y ω t) ∧
      ∀ᵐ ω ∂μ, ∀ r : ℝ≥0, σ ω = ↑r → ∀ u,
        Y ω (r+u) = flowMap P α (X ω r,shiftedMeasure N r ω) u := by
  obtain ⟨Y,hy,hr,_⟩ := strong_continuation_ae hσ hf N P (hx.sample_meas hσ hf)
  refine ⟨Y,hy,(hx.restrict hle).unique hy hσ hf,?_⟩
  filter_upwards [hr,finiteVersion_ae hf] with ω hw he r hs u
  have h := hw r hs u
  rw [show finiteVersion σ ω = r from WithTop.coe_injective (he.trans hs)] at h
  exact h

/-- Pathwise comparison after a later stop. The same shifted measure and
one event for every future offset are used for both solutions. -/
theorem ordered_restart_ae (hσ : IsStoppingTime F σ) (hf : ∀ᵐ ω ∂μ, σ ω ≠ ⊤)
    (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y) (hle : ∀ᵐ ω ∂μ, τ ω ≤ σ ω) :
    ∀ᵐ ω ∂μ, ∀ r : ℝ≥0, σ ω = ↑r → ∀ u,
      X ω (r+u) = flowMap P α (X ω r,shiftedMeasure N r ω) u ∧
      Y ω (r+u) = flowMap P α (Y ω r,shiftedMeasure N r ω) u ∧
      (X ω r ≤ Y ω r → X ω (r+u) ≤ Y ω (r+u)) := by
  have hu := hx.restrict hle
  have hv := hy.restrict hle
  filter_upwards [hu.reader hσ hf,hv.reader hσ hf,hu.order hv hσ hf,finiteVersion_ae hf]
    with ω h1 h2 h3 he r hr u
  have e : finiteVersion σ ω = r := WithTop.coe_injective (he.trans hr)
  rw [e] at h1 h2 h3
  exact ⟨h1 r hr u,h2 r hr u,fun h => (h3 h _ (hr.trans_le (WithTop.coe_le_coe.mpr
    (show r ≤ r+u from le_self_add)))).1⟩


/-- Composition for the actual causal map. The event may depend on the
given input and the two stops, but not on the future offset. -/
theorem flowMap_restart_ae (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) (hg : ∀ᵐ ω ∂μ, σ ω ≠ ⊤) (hle : ∀ᵐ ω ∂μ, τ ω ≤ σ ω)
    (N : MarkedPRM α μ F) (P : Model D) (ha : Measurable[hτ.measurableSpace] a) :
    ∀ᵐ ω ∂μ, ∀ s r : ℝ≥0, τ ω = ↑s → σ ω = ↑r → ∀ u,
      flowMap P α (a ω,shiftedMeasure N s ω) (r-s+u) =
        flowMap P α (flowMap P α (a ω,shiftedMeasure N s ω) (r-s),shiftedMeasure N r ω) u := by
  obtain ⟨X,hx,hr,_⟩ := strong_continuation_ae hτ hf N P ha
  filter_upwards [hr,(hx.restrict hle).reader hσ hg,hle,finiteVersion_ae hg]
    with ω hu hv hw he s r hs hr' u
  have hsr : s ≤ r := WithTop.coe_le_coe.mp (hs.symm.le.trans (hw.trans hr'.le))
  have h := hv r hr' u
  rw [show finiteVersion σ ω = r from WithTop.coe_injective (he.trans hr')] at h
  rw [← hu s hs (r-s+u),← hu s hs (r-s),← add_assoc,add_tsub_cancel_of_le hsr]
  exact h

/-- Comparison formulated solely on the two inputs to the same map. -/
theorem flowMap_order_ae (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (N : MarkedPRM α μ F) (P : Model D) (ha : Measurable[hτ.measurableSpace] a)
    (hb : Measurable[hτ.measurableSpace] b) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, τ ω = ↑s → a ω ≤ b ω → ∀ u,
      flowMap P α (a ω,shiftedMeasure N s ω) u ≤ flowMap P α (b ω,shiftedMeasure N s ω) u ∧
      (0 ≤ a ω → 0 ≤ flowMap P α (a ω,shiftedMeasure N s ω) u) := by
  obtain ⟨X,hx,hu,_⟩ := strong_continuation_ae hτ hf N P ha
  obtain ⟨Y,hy,hv,_⟩ := strong_continuation_ae hτ hf N P hb
  filter_upwards [hu,hv,hx.order hy hτ hf] with ω h1 h2 h3 s hs hab u
  rw [← h1 s hs u,← h2 s hs u]
  exact h3 hab _ (hs.trans_le (WithTop.coe_le_coe.mpr le_self_add))


end Unified.Theory11
