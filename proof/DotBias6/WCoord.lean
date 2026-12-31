import DotBias6.WTerminal
open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}


open scoped RealInnerProductSpace
variable {r V : ℝ≥0} {G : Set Ω} {Q : Measure Ω} {R : Theory05.Walsh.Field Ω}
  {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable κ]
  {K : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}
  {a B : ℝ} {τ b : Ω → ℝ≥0}

theorem at_stop_meas {J : ℝ≥0 → Ω → E} (ha : Adapted F J)
    (hc : ∀ ω, Continuous (fun t => J t ω))
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : ∀ ω, τ ω ≤ T) :
    Measurable (fun ω => J (τ ω) ω) := by
  have hu : StronglyAdapted F J := fun t => (ha t).stronglyMeasurable
  convert (hu.stronglyMeasurable_stoppedProcess hc hτ T).measurable using 1
  funext ω
  change _ = J (timeCap (τ ω) T) ω
  have he : timeCap (τ ω) T = τ ω :=
    WithTop.coe_injective ((cap_coe _ _).trans (min_eq_right (WithTop.coe_le_coe.mpr (ht ω))))
  rw [he]

theorem at_stop_hilbert (hac : Q ≪ P) (hw : WalshMoment W Q T R)
    (e : HilbertBasis κ ℝ E)
    (hr : r ≤ V) (hv : V ≤ T) (h : Tail.Pred F K)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 r V K ω ≠ ∞)
    (hz : ∀ ω s y, b ω < s → K s ω y = 0)
    (hi : Tail.Walsh W e h hf N)
    (ha : 0 ≤ a) (hA : ∀ᵐ ω ∂Q, Tail.clock 2 r (b ω) R ω ≤ ENNReal.ofReal a)
    (hB : ∀ᵐ ω ∂Q, Tail.clock 2 r V K ω ≤ ENNReal.ofReal B)
    (hG : MeasurableSet[F r] G)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : ∀ ω, τ ω ≤ T) :
    (∫⁻ ω in G, ‖N (τ ω) ω‖ₑ^2 ∂Q) ≤
      (32 + 8 * ENNReal.ofReal a) * ENNReal.ofReal B * Q G := by
  classical
  let c := Tail.gaussCoord W e h hf
  let Z := fun i ω => ENNReal.ofReal ((c i (τ ω) ω)^2)
  let D := fun i => Tail.window r V (Tail.component e K i)
  have hd i : PredictableField F (D i) := (Tail.component_pred e h i).timeWindow r V
  have hm i : Measurable (Z i) := ((at_stop_meas (Tail.gaussCoord_adapted W e h hf i)
    (Tail.gaussCoord_continuous W e h hf i) hτ ht).pow_const 2).ennreal_ofReal
  have hs (i) : (∫⁻ ω in G, Z i ω ∂Q) ≤
      (32 + 8 * ENNReal.ofReal a) * ∫⁻ ω in G, pathEnergy (D i) T ω ∂Q := by
    apply hw (hd i) (Tail.gaussCoord_local e hf i) (hr.trans hv) _ ha hA hG hτ ht
    intro ω s y he
    by_cases hu : s ∈ Ioc r V
    · have hb : b ω < s := lt_of_not_ge (fun h' => he ⟨hu.1,h'⟩)
      simp [D,Tail.window,hu,Tail.component,hz _ _ _ hb]
    · simp [D,Tail.window,hu]
  let L := fun (u : Finset κ) ω => ∑ i ∈ u, Z i ω
  have hL (u : Finset κ) : AEMeasurable (L u) (Q.restrict G) :=
    (Finset.measurable_fun_sum u (fun i _ => hm i)).aemeasurable
  have hmo : Monotone L := fun u w huw ω => Finset.sum_le_sum_of_subset huw
  refine le_trans (b := ∫⁻ ω in G, ⨆ u, L u ω ∂Q) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae (hac.ae_le hi.2.2)] with ω he
    have hp := e.hasSum_norm_inner_sq (N (τ ω) ω)
    simp only [he,Real.norm_eq_abs,sq_abs] at hp
    have hx := ENNReal.tendsto_ofReal hp
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    apply le_of_tendsto hx
    filter_upwards with u
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact le_iSup (fun w => L w ω) u
  · rw [lintegral_iSup_directed hL hmo.directed_le]
    apply iSup_le
    intro u
    change (∫⁻ ω in G, ∑ i ∈ u, Z i ω ∂Q) ≤ _
    rw [lintegral_finsetSum _ (fun i _ => hm i)]
    refine (Finset.sum_le_sum (fun i _ => hs i)).trans ?_
    have hf' i : Measurable (pathEnergy (D i) T) :=
      ((hd i).measurable_pathEnergy T).mono (F.le T) le_rfl
    rw [← Finset.mul_sum,← lintegral_finsetSum _ (fun i _ => hf' i),mul_assoc,
      ← setLIntegral_const]
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with ω hw'
    have he := Tail.energy_eq (Tail.window_pred (Tail.project_coordinates e h u) r V) T ω
    simp only [Tail.coord_window,Tail.energy_window_eq,min_eq_right hv] at he
    have hk := Tail.clock_mono (show (0:ℝ) ≤ 2 by norm_num)
      (Tail.project_le e u (H := K)) r V ω
    rw [Tail.clock_two,he] at hk
    refine le_trans ?_ (hk.trans hw')
    rw [← Finset.sum_finset_coe]
    exact le_rfl

#print axioms at_stop_meas
#print axioms at_stop_hilbert
end DotBias6
