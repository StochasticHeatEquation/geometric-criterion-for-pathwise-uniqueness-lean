import L10A2.Actual
import SHEUnified.R2.InsertionMeasure
import Unified.Theory10.BandSource

/-! Exact initial and strictly earlier insertions. Simultaneous rows are not merged or discarded. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

open SHEUnified.R2
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    {S : ℝ≥0} {ξ : Ω → FiniteMeasure ℝ} {I : Inserts F n}

def liftPoint := Prod.map NNReal.toReal (id : ℝ → ℝ)

theorem lift_meas : Measurable liftPoint := by
  change Measurable (fun p : ℝ≥0 × ℝ => ((p.1:ℝ),p.2))
  exact (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd

def table (S : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) : Measure Pt :=
  (emittedMass S ξ I ω).toMeasure.map liftPoint

instance table_finite (S : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) :
    IsFiniteMeasure (table S ξ I ω) := by unfold table; infer_instance

theorem trace_table (D : Dom) (S : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ)
    (I : Inserts F n) (ω : Ω) (hf : BTest φ) :
    (∫ q, trace D S φ q ∂table S ξ I ω) = priorStart S (endpoint D S) ξ I φ ω := by
  have h := trace_bt D S hf
  let f := fun p : ℝ≥0 × ℝ => trace D S φ (liftPoint p)
  have h' : BTest f := by
    obtain ⟨hm,B,hb⟩ := h
    exact ⟨hm.comp lift_meas,B,fun p => hb _⟩
  have he (s : ℝ≥0) (hs : s ≤ S) (μ : FiniteMeasure ℝ) :
      massRead f s μ = massRead (endpoint D S φ) s μ := by
    apply integral_congr_ae
    filter_upwards with y
    exact (trace_pulse D S s φ y).trans (ite_eq_left hs)
  rw [table,integral_map lift_meas.aemeasurable h.1.aestronglyMeasurable]
  change (∫ p, f p ∂(emittedMass S ξ I ω).toMeasure) = _
  rw [emitted_mass_read S ξ I ω h',he 0 bot_le,priorStart,startRead]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i _
  by_cases hi : I.time i ω < (S : WithTop ℝ≥0)
  · have hs : (I.time i ω).untopA < S := by
      rw [← WithTop.coe_lt_coe,WithTop.untopA_eq_untop (hi.trans (WithTop.coe_lt_top S)).ne,
        WithTop.coe_untop]
      exact hi
    rw [ite_eq_left hi,ite_eq_left hi,impulseTest,he _ hs.le]
  rw [ite_eq_right hi,ite_eq_right hi]

theorem k_input_ae (D : Dom) (T : ℝ≥0) (M : Measure Pt) [IsFiniteMeasure M] :
    ∀ᵐ p ∂strip T, Integrable (fun q => k D 0 q p) M := by
  have h := flow_prod D le_rfl T (measurable_const (a := (1:ℝ)))
    (integrable_const (μ := M) 1)
  simpa only [one_mul] using h.prod_left_ae

theorem start_add (D : Dom) (T : ℝ≥0) (M N : Measure Pt) [IsFiniteMeasure M]
    [IsFiniteMeasure N] :
    start D 0 (M + N) =ᵐ[strip T] fun p => start D 0 M p + start D 0 N p := by
  filter_upwards [k_input_ae D T M,k_input_ae D T N] with p hp hp'
  exact integral_add_measure hp hp'

def initial : Dom → (Ω → FiniteMeasure ℝ) → Ω → Pt → ℝ
  | none => startFlow
  | some V => V.initial Wiener

def impulse : Dom → WithTop ℝ≥0 → FiniteMeasure ℝ → Pt → ℝ
  | none => impulseFlow
  | some V => V.impulse Wiener

theorem pulse_free (s : ℝ≥0) (μ : FiniteMeasure ℝ) (p : Pt) (h : (s:ℝ) < p.1) :
    (∫ y, k none 0 ((s:ℝ),y) p ∂μ.toMeasure) = HeatStart.evolve μ (p.1-s) p.2 := by
  apply integral_congr_ae
  filter_upwards with y
  have ht : 0 ≤ (s:ℝ) ∧ (s:ℝ) < p.1 := ⟨s.coe_nonneg,h⟩
  simp only [k,ite_eq_left ht,row,neg_zero,zero_mul,Real.exp_zero,one_mul]
  rw [← neg_sub p.2 y,heatKernel_neg]

theorem pulse_window (V : Window) (s : ℝ≥0) (μ : FiniteMeasure ℝ)
    (p : Pt) (h : (s:ℝ) < p.1) :
    (∫ y, k (some V) 0 ((s:ℝ),y) p ∂μ.toMeasure) = V.massFlow Wiener μ (p.1-s) p.2 := by
  have ht : 0 ≤ (s:ℝ) ∧ (s:ℝ) < p.1 := ⟨s.coe_nonneg,h⟩
  simp only [k,ite_eq_left ht,row,neg_zero,zero_mul,Real.exp_zero,one_mul,Window.massFlow]

omit m in
theorem initial_eq (D : Dom) (ξ : Ω → FiniteMeasure ℝ) (ω : Ω) (p : Pt) (h : 0 < p.1) :
    (∫ y, k D 0 (0,y) p ∂(ξ ω).toMeasure) = initial D ξ ω p := by
  cases D with
  | none =>
    simpa only [initial,startFlow,NNReal.coe_zero,sub_zero] using pulse_free 0 (ξ ω) p h
  | some V =>
    simpa only [initial,Window.initial,NNReal.coe_zero,sub_zero] using
      pulse_window V 0 (ξ ω) p h

theorem timed_eq (D : Dom) (S : ℝ≥0) (τ : WithTop ℝ≥0) (μ : FiniteMeasure ℝ)
    (p : Pt) (hp : p.1 ∈ Ioc (0:ℝ) (S:ℝ)) :
    (∫ z, k D 0 (liftPoint z) p ∂(timedMass S τ μ).toMeasure) =
    if τ < (p.1.toNNReal : WithTop ℝ≥0) then impulse D τ μ p else 0 := by
  have hm : Measurable (fun z => k D 0 (liftPoint z) p) :=
    (k_meas D 0).comp (lift_meas.prodMk measurable_const)
  have hle : (p.1.toNNReal : WithTop ℝ≥0) ≤ (S : WithTop ℝ≥0) := by
    rw [WithTop.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ hp.1.le]
    exact hp.2
  by_cases hτ : τ < (S : WithTop ℝ≥0)
  · have he : τ < (p.1.toNNReal : WithTop ℝ≥0) ↔ (τ.untopA:ℝ) < p.1 := by
      have eq : (τ.untopA : WithTop ℝ≥0) = τ := by
        rw [WithTop.untopA_eq_untop (hτ.trans (WithTop.coe_lt_top S)).ne,WithTop.coe_untop]
      calc
        τ < (p.1.toNNReal : WithTop ℝ≥0) ↔
            (τ.untopA : WithTop ℝ≥0) < (p.1.toNNReal : WithTop ℝ≥0) := by rw [eq]
        _ ↔ _ := by rw [WithTop.coe_lt_coe,← NNReal.coe_lt_coe,Real.coe_toNNReal _ hp.1.le]
    rw [timedMass,ite_eq_left hτ,FiniteMeasure.toMeasure_map,
      integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
    by_cases h : (τ.untopA:ℝ) < p.1
    · rw [ite_eq_left (he.mpr h)]
      cases D with
      | none => exact pulse_free _ μ p h
      | some V => exact pulse_window V _ μ p h
    rw [ite_eq_right (mt he.mp h)]
    change (∫ y, k D 0 ((τ.untopA:ℝ),y) p ∂μ.toMeasure) = 0
    simp [k,h]
  have hz : ¬τ < (p.1.toNNReal : WithTop ℝ≥0) := fun ht => hτ (ht.trans_le hle)
  rw [timedMass,ite_eq_right hτ,ite_eq_right hz]
  simp

theorem start_table (D : Dom) (S : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ)
    (I : Inserts F n) (ω : Ω) :
    start D 0 (table S ξ I ω) =ᵐ[strip S]
      beforeInput I (initial D ξ) (impulse D) ω := by
  let M := (ξ ω).map (Prod.mk (0 : ℝ≥0))
  let A (i : Fin n) := timedMass S (I.time i ω) (I.mass i ω)
  have hi (ν : FiniteMeasure (ℝ≥0 × ℝ)) :
      ∀ᵐ p ∂strip S, Integrable (fun q => k D 0 (liftPoint q) p) ν.toMeasure := by
    filter_upwards [k_input_ae D S (ν.toMeasure.map liftPoint)] with p hp
    exact hp.comp_measurable lift_meas
  have ht : ∀ᵐ p ∂strip S, p.1 ∈ Ioc (0:ℝ) (S:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht,hi M,hi (∑ i,A i),ae_all_iff.mpr (fun i => hi (A i))] with p hp hm hs he
  have mk : Measurable (fun q => k D 0 q p) :=
    (k_meas D 0).comp (measurable_id.prodMk measurable_const)
  rw [start,table,integral_map lift_meas.aemeasurable mk.aestronglyMeasurable]
  change (∫ q, k D 0 (liftPoint q) p ∂(M + ∑ i,A i).toMeasure) = _
  rw [FiniteMeasure.toMeasure_add,integral_add_measure hm hs,
    FiniteMeasure.toMeasure_sum,integral_finsetSum_measure (fun i _ => he i),beforeInput]
  apply congrArg₂ (· + ·)
  · unfold M
    rw [FiniteMeasure.toMeasure_map, integral_map measurable_prodMk_left.aemeasurable
      (show Measurable (fun z => k D 0 (liftPoint z) p) from mk.comp lift_meas).aestronglyMeasurable]
    exact initial_eq D ξ ω p hp.1
  exact Finset.sum_congr rfl (fun i _ => timed_eq D S _ _ p hp)

end Unified.Theory11.BandClosure.A2
end
