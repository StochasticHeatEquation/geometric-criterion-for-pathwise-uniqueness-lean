import TriHeatRecord

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

def held (u : Paths.Field Ω) (x : Ω) (Δ : Type*) : Paths.Field Δ :=
  fun t _ => u t x

def FibreClock (P : Measure Ω) (κ : Kernel Ω (Space × Δ))
    (a γ : ℝ) (u : Paths.Field Ω) : Prop :=
  ∀ᵐ x ∂P, ∀ᵐ z ∂κ x, ∀ t : ℝ≥0,
    (∫⁻ p, Clock.power
      (Triangle.source a γ (held u x (Space × Δ)) (recordGap Δ)) a z p
        ∂Clock.spaceTime t) < ∞

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem kernel_law (j : Joint (twice P) f₀ V₀ A B Q₀ φ) (mr : Measurable R)
    (eq : P ⊗ₘ κ = Q₀.map (fun z => (unfst P z,recordRead R z))) :
    MeasurePreserving (fun z => (lowerSide P Q₀ z,(addedPath Q₀ z,R (old Q₀ z))))
      (prob Q₀) (P ⊗ₘ κ) := by
  have hp : Measurable (fun z => (unfst P z,recordRead R z)) :=
    (marginal j).measurable.prodMk (measurable_snd.prodMk (mr.comp measurable_fst))
  have hm : Measurable (fun z => (lowerSide P Q₀ z,(addedPath Q₀ z,R (old Q₀ z)))) :=
    ((first_law P).measurable.comp (meas_old Q₀)).prodMk
    ((meas_path Q₀).prodMk (mr.comp (meas_old Q₀)))
  refine ⟨hm,?_⟩
  ext S hs
  rw [eq,Measure.map_apply hm hs,Measure.map_apply hp hs]
  rfl

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Layers.fibres (l : Layers P F a γ μ Z u Q₀)
    (pu : Paths.PredictableField F.predictable u)
    (j : Joint (twice P) f₀ V₀ A B Q₀ φ) (mr : Measurable R)
    (eq : P ⊗ₘ κ = Q₀.map (fun z => (unfst P z,recordRead R z))) :
    FibreClock P κ a γ u := by
  have law := kernel_law j mr eq
  have pv : Paths.PredictableField (fullHistory (Ω × Space × Δ)).predictable
      (recordAmp a γ u Δ) :=
    split_predict pu (known_gap P F R) a γ
  have atN (i : ℕ) : ∀ᵐ z ∂P ⊗ₘ κ,
      (∫⁻ p, Clock.power (recordAmp a γ u Δ) a z p ∂Clock.spaceTime i) < ∞ := by
    rw [← law.map_eq]
    refine (ae_map_iff law.measurable.aemeasurable
      (measurableSet_lt (clock_meas pv a i) measurable_const)).mpr ?_
    exact l.clock.mono fun z hz => hz i
  have ee := Measure.ae_ae_of_ae_compProd (ae_all_iff.mpr atN)
  filter_upwards [ee] with x hx
  filter_upwards [hx] with z hz t
  obtain ⟨i,hi⟩ := exists_nat_ge t
  exact lt_of_le_of_lt (clock_sub _ a z hi) (hz i)

structure CausalLimit (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (a γ : ℝ) (u : Paths.Field Ω) (Q : Measure (Twice P × Space))
    [IsProbabilityMeasure Q] (R : Twice P → Δ) (κ : Kernel Ω (Space × Δ)) : Prop where
  joint : P ⊗ₘ κ = Q.map (fun z => (unfst P z,recordRead R z))
  causal : IsCausal F (recordPast P F R) κ
  predictable : Paths.PredictableField (recordPast P F R).predictable (recordGap Δ)
  density : path (recordGap Δ) = Prod.fst
  clock : FibreClock P κ a γ u

theorem Layers.disintegrate (l : Layers P F a γ μ Z u Q₀)
    (pu : Paths.PredictableField F.predictable u)
    (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (hx : ∀ i t, seen (path (V₀ (φ i))) t ≤ productF P F t)
    (hm : ∀ i, Measurable (path (V₀ (φ i))))
    (mr : Measurable R) :
    ∃ (κ : Kernel Ω (Space × Δ)) (_ : IsMarkovKernel κ),
      CausalLimit P F a γ u Q₀ R κ := by
  obtain ⟨κ,pk,hk,ck⟩ := j.causal hx hm mr
  exact ⟨κ,pk,hk,ck,known_gap P F R,record_path Δ,l.fibres pu j mr hk⟩

end SHEUnified.TriHeat
end
