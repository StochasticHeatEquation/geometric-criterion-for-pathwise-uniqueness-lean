import DotBias6.ActualConditional
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Couple Unified.BridgeScale
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]


variable {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

def pinAt (Z : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) := Z (min t T)

theorem pinAt_eq {t : ℝ≥0} (h : t ≤ T) : pinAt Z T t = Z t := by
  rw [pinAt,min_eq_left h]

theorem pinAt_law (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Bias.law P (pinAt Z T) T = Bias.law P Z T := by
  simp [Bias.law,pinAt]

theorem pinAt_martingale (hm : Martingale Z F P) (T : ℝ≥0) :
    Martingale (pinAt Z T) F P := by
  have ha : Adapted F (pinAt Z T) :=
    fun t => (hm.1 (min t T)).measurable.mono (F.mono (min_le_left ..)) le_rfl
  refine ⟨fun t => (ha t).stronglyMeasurable,?_⟩
  intro s t hst
  by_cases h : s ≤ T
  · rw [pinAt_eq h]
    exact hm.condExp_ae_eq (le_min hst h)
  have h' := le_of_not_ge h
  rw [pinAt,pinAt,min_eq_right h',min_eq_right (h'.trans hst)]
  exact (condExp_of_stronglyMeasurable (F.le _) ((hm.1 T).mono (F.mono h')) (hm.integrable _)).eventuallyEq

theorem pinAt_cadlag {f : ℝ≥0 → ℝ} (h : IsCadlag f) (T : ℝ≥0) :
    IsCadlag (fun t => f (min t T)) := by
  constructor
  · intro t
    change Tendsto (fun u => f (min u T)) (𝓝[>] t) (𝓝 (f (min t T)))
    rcases lt_or_ge t T with ht | ht
    · rw [min_eq_left ht.le]
      refine (h.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs
      exact congrArg f (min_eq_left (le_of_lt hs)).symm
    · rw [min_eq_right ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact congrArg f (min_eq_right (ht.trans (le_of_lt hs))).symm
  · intro t
    rcases le_or_gt t T with ht | ht
    · obtain ⟨a,ha⟩ := h.tendsto_nhdsLT t
      refine ⟨a,ha.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact congrArg f (min_eq_left ((le_of_lt hs).trans ht)).symm
    · refine ⟨f T,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s hs
      exact congrArg f (min_eq_right (le_of_lt hs)).symm

theorem pinAt_left (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) {t T : ℝ≥0} (ht : t ≤ T)
    (hp : 0 < t) (h : IsCadlag (fun s => Z s ω)) :
    Function.leftLim (fun s => pinAt Z T s ω) t = Function.leftLim (fun s => Z s ω) t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  refine leftLim_eq_of_tendsto ((h.tendsto_nhdsLT_leftLim t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [pinAt_eq (show s ≤ T from (le_of_lt hs).trans ht)]

theorem pinAt_nonneg (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ pinAt (ratio X Y d) T t ω := by
  have h : ∀ᵐ ω ∂P, ∀ t, (Y (min t T) ω : Measure ℝ) ≤ (X (min t T) ω : Measure ℝ) :=
    ho.mono fun ω hω t => hω _ (min_le_right ..)
  exact ratio_nonneg (X := fun t => X (min t T)) (Y := fun t => Y (min t T)) h hd

theorem current_through {α : ℝ} (hx : Paths.WeakData P F α μ X u)
    (hy : Paths.WeakData P F α ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), s.toNNReal ≤ T → ∀ᵐ y ∂volume,
      v s.toNNReal ω y ≤ u s.toNNReal ω y := by
  filter_upwards [hx.cadlag,hy.cadlag,Measure.ae_ae_of_ae_prod hx.leftDensity,
    Measure.ae_ae_of_ae_prod hy.leftDensity,ho] with ω hX hY hu hv hw
  filter_upwards [hu,hv,ae_restrict_of_ae (Mild.current_eq_left hX),
    ae_restrict_of_ae (Mild.current_eq_left hY)] with s hs hs' h₁ h₂ ht
  have h : Paths.densityMeasure (v s.toNNReal ω) ≤ Paths.densityMeasure (u s.toNNReal ω) := by
    rw [← hs, ← hs', ← h₁, ← h₂]
    exact hw _ ht
  have hm : Measurable (fun y => (v s.toNNReal ω y : ℝ≥0∞)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hy.predictable
    exact (hv'.comp (measurable_prodMk_left (x := (s.toNNReal,ω)))).coe_nnreal_ennreal
  have hle : (fun y => (v s.toNNReal ω y : ℝ≥0∞)) ≤ᵐ[volume]
      (fun y => (u s.toNNReal ω y : ℝ≥0∞)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun B hB _ => ?_
    simpa only [Paths.densityMeasure,withDensity_apply _ hB] using (h B)
  exact hle.mono fun _ h' => ENNReal.coe_le_coe.mp h'

#print axioms pinAt_martingale
#print axioms pinAt_cadlag
#print axioms pinAt_left
#print axioms pinAt_nonneg
#print axioms current_through
end DotBias6
