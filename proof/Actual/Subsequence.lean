import Actual.RawTight
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open TopologicalSpace

theorem TightRV.subseq {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {E : Type*} [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Z : ∀ n, Ωn n → E}
    (ht : TightRV Pn Z) (hm : ∀ n, Measurable (Z n)) :
    ∃ (ν : ProbabilityMeasure E) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoInDistribution (fun n => Z (φ n)) atTop id (fun n => Pn (φ n)) (ν : Measure E) := by
  have hi (n) : IsProbabilityMeasure ((Pn n).map (Z n)) := ⟨by rw [Measure.map_apply (hm n) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let p := fun n => ((Pn n).map (Z n)).toProbabilityMeasure
  have hs : IsTightMeasureSet {x | ∃ u ∈ Set.range p, (u : Measure E) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K,hK,hb⟩ := ht ε hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    change (Pn n).map (Z n) Kᶜ ≤ ε
    rw [Measure.map_apply (hm n) hK.measurableSet.compl]
    exact hb n
  obtain ⟨ν,_,φ,hφ,he⟩ := (isCompact_closure_of_isTightMeasureSet (S:=Set.range p) hs).tendsto_subseq
    (x:=p) (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,φ,hφ,fun n => (hm (φ n)).aemeasurable,measurable_id.aemeasurable,?_⟩
  rw [show ((ν:Measure E).map id).toProbabilityMeasure = ν from
    ProbabilityMeasure.toMeasure_injective Measure.map_id]
  exact he

open Driven PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Vn" => (fun n => stage (D n) (L n) μ b (hp n) h.range)

abbrev State := Space × ArrayR
def JointLimit (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (Z : ∀ n, Ωn n → State) :=
  ∃ (ν : ProbabilityMeasure State) (φ : ℕ → ℕ), StrictMono φ ∧
    TendstoInDistribution (fun n => Z (φ n)) atTop id (fun n => Pn (φ n)) (ν : Measure State)

omit [∀ n, (Fn n).IsRightContinuous] in
theorem pair_meas (n : ℕ) : Measurable (pairAt (D n) (L n) μ b (hp n) h.range) :=
  (path_meas (stage_pred (D n) (L n) μ b (hp n) h.range)
    (stage_rep (D n) (L n) μ b (hp n) h.range)).prodMk (raw_meas _ _)

theorem joint_limit (hj : ∀ n, 2 ≤ j n) (hc : C ≠ ∞)
    (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    JointLimit Pn (fun n => pairAt (D n) (L n) μ b (hp n) h.range) :=
  (joint_tight D L μ b hp h hj hc hs).subseq (pair_meas D L μ b hp h)

theorem gaussian_subseq (b : Scheme 2) (hj : ∀ n, 2 ≤ j n)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    JointLimit Pn (fun n => pairAt (D n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')) :=
  joint_limit D (fun n => atomic δ (hp n)) μ b hp ⟨by norm_num,le_rfl,hg,hg'⟩ hj
    (C:=2) (by norm_num) (fun n => atomic_scale δ (hp n))

theorem stable_subseq (b : Scheme δ.val) (hj : ∀ n, 2 ≤ j n)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    JointLimit Pn (fun n => pairAt (D n) (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg')) :=
  joint_limit D (fun n => truncated δ (hp n)) μ b hp ⟨δ.property.1,δ.property.2.le,hg,hg'⟩ hj
    (C:=BridgeScale.C δ) (BridgeScale.C_lt_top δ).ne (fun n => truncated_scale δ (hp n))

end SHEClosed.Actual.Tight
