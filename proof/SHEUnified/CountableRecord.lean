import SHEUnified.ChainLimits
import SHEUnified.WindowCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Set Unified.Theory14
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified

/-- One countable standard Borel record of the whole configuration. -/
abbrev ChainCode := ℕ → WindowCode

variable {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {d : ℕ} {v : ℝ} {A : Ω → Set (ℝ × M)}

def chainRecord (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    (ω : Ω) : ChainCode :=
  fun n => windowRecord I (univ ×ˢ spanningSets η n) ω

theorem chainRecord_exact (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A) :
    Measurable (chainRecord I) ∧ ∀ᵐ ω ∂P, ∀ n : ℕ,
      windowPoints M (chainRecord I ω n) = (univ ×ˢ spanningSets η n) ∩ A ω := by
  have good (n : ℕ) := windowRecord_exact I (poisson_time_simple I)
    (MeasurableSet.univ.prod (measurableSet_spanningSets η n)) (by
      rw [Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_spanningSets_lt_top η n).ne)
  exact ⟨measurable_pi_iff.mpr (fun n => (good n).1),ae_all_iff.mpr fun n => (good n).2⟩

theorem chainRecord_points (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A) :
    ∀ᵐ ω ∂P, (⋃ n : ℕ, windowPoints M (chainRecord I ω n)) = A ω := by
  filter_upwards [(chainRecord_exact I).2] with ω h
  ext p
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    rw [h n] at hn
    exact hn.2
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets η n by
      rw [iUnion_spanningSets]; exact mem_univ _)
    exact mem_iUnion.mpr ⟨n,by rw [h n]; exact ⟨⟨mem_univ _,hn⟩,hp⟩⟩

variable (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)

/-- A single Borel function of the recorded counts. Its construction
does not refer to the original space, path, law or choice of tests.
The liminf only supplies a total definition on nonconvergent records. -/
def recordValue (v : ℝ) (z : ChainCode) : State d := fun i =>
  (liminf (fun n => (finiteTerminal S f F v (readWindow M (z n)) i : ℝ≥0∞)) atTop).toNNReal

theorem recordValue_measurable (hcalc : MeasurableConstruction S f F v) :
    Measurable (recordValue S f F v) := by
  have hm := readWindow_measurable (finiteTerminal S f F v) hcalc
  unfold recordValue
  apply measurable_pi_iff.mpr
  intro i
  apply Measurable.ennreal_toNNReal
  apply Measurable.liminf
  intro n
  exact ((measurable_pi_apply i).comp (hm.comp (measurable_pi_apply n))).coe_nnreal_ennreal

theorem chainRecord_stabilizes (hv : 0 < v)
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    (flow : FlowOn v F) (V U : Ω → ℝ → State d)
    (he : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (A ω) (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (A ω) (U ω)).Finite) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, V ω v =
      finiteTerminal S f F v (readWindow M (chainRecord I ω n)) := by
  filter_upwards [he,hf,poisson_time_simple I,record_times I,(chainRecord_exact I).2]
    with ω h fin hs ht hr
  filter_upwards [eventual_cover η fin] with n hn
  let w := readWindow M (chainRecord I ω n)
  have sub : {p | p ∈ w} ⊆ A ω := (hr n).subset.trans inter_subset_right
  have retain : acceptedSet S v Prod.fst (A ω) (U ω) ⊆ {p | p ∈ w} :=
    fun _ hp => (hr n).symm.subset ⟨hn hp,hp.1⟩
  have ord : timeOrdered w := readWindow_ordered M _
  have timed : ∀ p ∈ w, p.1 ∈ Ioc 0 v := fun p hp => ht p (sub hp)
  obtain ⟨hx,hq⟩ := replay_interlaces S f F flow hv ord timed
  change V ω v = finiteTerminal S f F v w
  rw [finiteTerminal,if_pos (And.intro ord timed)]
  exact (same_after_window hv hs h fin sub retain hx hq).trans (replay_terminal S f F timed)

/-- Explicit almost-sure equality for the original terminal state and
the Borel value of one record, and equality of their pushforward laws. -/
theorem chainRecord_terminal (hv : 0 < v)
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    (flow : FlowOn v F) (hcalc : MeasurableConstruction S f F v)
    (V U : Ω → ℝ → State d)
    (he : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (A ω) (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (A ω) (U ω)).Finite) :
    Measurable (chainRecord I) ∧ Measurable (recordValue S f F v) ∧
    (∀ᵐ ω ∂P, V ω v = recordValue S f F v (chainRecord I ω)) ∧
    P.map (fun ω => V ω v) = (P.map (chainRecord I)).map (recordValue S f F v) := by
  have mr := (chainRecord_exact I).1
  have mv := recordValue_measurable S f F hcalc
  have eq : (fun ω => V ω v) =ᵐ[P] recordValue S f F v ∘ chainRecord I := by
    filter_upwards [chainRecord_stabilizes S f F hv I flow V U he hf] with ω h
    funext i
    have lim : Tendsto (fun n =>
        (finiteTerminal S f F v (readWindow M (chainRecord I ω n)) i : ℝ≥0∞)) atTop
        (𝓝 (V ω v i : ℝ≥0∞)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [h] with n hn
      exact congrArg (fun s : State d => (s i : ℝ≥0∞)) hn
    change V ω v i = ENNReal.toNNReal (liminf (fun n =>
      (finiteTerminal S f F v (readWindow M (chainRecord I ω n)) i : ℝ≥0∞)) atTop)
    rw [lim.liminf_eq,ENNReal.toNNReal_coe]
  exact ⟨mr,mv,eq,(Measure.map_congr eq).trans (Measure.map_map mv mr).symm⟩

end SHEUnified
