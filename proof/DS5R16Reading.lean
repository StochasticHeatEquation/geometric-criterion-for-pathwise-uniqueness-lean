import DS5R16Calendar
import DS5CutBudget

/-! Pointwise calendar change followed by pushforward of the finite exit
    measure. There is no normalization, conditional division or positivity
    requirement on that measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 2100000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ξ : Type w} [mΞ : MeasurableSpace Ξ] {Q : Measure Ξ}
    {W : ℝ≥0 → Ξ → ℝ} {t : ℝ≥0} {x K q y : ℝ} {J : ℕ}

theorem window_survival_eq (ht : t ≤ 2) (Q : Measure Ξ) (W : ℝ≥0 → Ξ → ℝ)
    (J : ℕ) (x K q y : ℝ) :
    FarPair.survival Q W (window t x K q J) t 2 y =
      survival W Q J ((2-t : ℝ≥0) : ℝ) K q (y-x) := by
  unfold FarPair.survival survival
  apply congrArg Q.real
  ext z
  change (∀ u ∈ Icc t 2, y + W (u-t) z ∈ window t x K q J u) ↔
      z ∉ failure (fun _ => y-x) W J ((2-t : ℝ≥0) : ℝ) K q
  rw [stay_iff]
  constructor
  · intro pass i hi v hv
    have hle : v ≤ 2-t := hv.2.1
    have bound : v+t ≤ 2 := by
      calc
        v+t ≤ 2-t+t := by gcongr
        _ = 2 := tsub_add_cancel_of_le ht
    have h := pass (v+t) ⟨by simp,bound⟩ i hi
    rw [add_tsub_cancel_right] at h
    rw [show y-x + W v z = y + W v z - x by ring]
    exact h hv
  · intro pass u hu i hi hv
    rw [show y + W (u-t) z - x = y-x + W (u-t) z by ring]
    exact pass i hi (u-t) hv

theorem read_centered (ht : t ≤ 2) (brownian : IsBrownianReal W Q)
    (J : ℕ) (x K q : ℝ) (ν : Measure ℝ) :
    (∫ y, FarPair.survival Q W (window t x K q J) t 2 y ∂ν) =
      ∫ y, survival W Q J ((2-t : ℝ≥0) : ℝ) K q y ∂centered x ν := by
  have meas : Measurable (survival W Q J ((2-t : ℝ≥0) : ℝ) K q) := by
    rw [Wiener_survival brownian,windowRow_eq]
    exact iterate_meas Wiener_brownian _
  unfold centered
  have sub : Measurable (fun y : ℝ => y-x) := measurable_id.sub_const x
  rw [integral_map (μ:=ν) sub.aemeasurable meas.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (window_survival_eq ht Q W J x K q))

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h : ℝ}
    {p : Trial P F q H a K A h} {δ : Ω → State}

theorem initial_read (brownian : IsBrownianReal W Q)
    (ball : ∀ r ∈ Icc p.t 2, p.J r = window p.t p.x K q J r)
    {ν : ℝ≥0 → Ω → FiniteMeasure ℝ}
    (openState : ∀ᵐ z ∂P.restrict p.cut, ν p.t z = δ z)
    (pair : ∀ᵐ z ∂P, p.X 2 p.t z =
      ∫ y, FarPair.survival Q W p.J p.t 2 y ∂(ν p.t z : Measure ℝ)) :
    DS5.Cut.StartReading p δ W Q J := by
  have same : FarPair.survival Q W p.J p.t 2 =
      FarPair.survival Q W (window p.t p.x K q J) p.t 2 := by
    funext y
    unfold FarPair.survival
    apply congrArg Q.real
    ext z
    simp only [mem_ofPred_eq]
    exact forall_congr' fun r => forall_congr' fun hr => by rw [ball r hr]
  filter_upwards [ae_restrict_of_ae pair,openState] with z hz he
  rw [hz,he,same]
  exact read_centered p.time brownian J p.x K q _

theorem real_calendar_cut (hk : 0 < K) (hj : h = s J) (small : h ≤ 1/8)
    (ball : ∀ r ∈ Icc p.t 2, p.J r = window p.t p.x K q J r)
    {ν : ℝ≥0 → Ω → FiniteMeasure ℝ}
    (openState : ∀ᵐ z ∂P.restrict p.cut, ν p.t z = δ z)
    (sup : ∀ r ∈ Icc p.t 2, ∀ᵐ z ∂P, (ν r z : Measure ℝ) (p.J r)ᶜ = 0)
    (mass : ∀ r ∈ Icc p.t 2, ∀ᵐ z ∂P, p.mass r z = (ν r z : Measure ℝ).real univ)
    (pair : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, ∀ᵐ z ∂P, p.X v r z =
      ∫ y, FarPair.survival Wiener coord p.J r v y ∂(ν r z : Measure ℝ)) :
    p.KilledAt PathR ∧ DS5.Cut.StartReading p δ coord Wiener J := by
  have s₀ := calendar_schedule (J:=J) (hj ▸ small) p.tx.1 hk p.x q
  refine ⟨⟨inferInstance,Wiener,inferInstance,coord,ν,?_,sup,mass,pair⟩,
    initial_read Wiener_brownian ball openState
      (pair 2 ⟨p.time,le_rfl⟩ p.t ⟨le_rfl,p.time⟩)⟩
  have sets (v : ℝ≥0) (hv : v ∈ Icc p.t 2) (r : ℝ≥0) (hr : r ∈ Icc p.t v) (y : ℝ) :
      {z | ∀ u ∈ Icc r v, y + coord (u-r) z ∈ p.J u} =
        {z | ∀ u ∈ Icc r v, y + coord (u-r) z ∈ window p.t p.x K q J u} := by
    ext z
    simp only [mem_ofPred_eq]
    exact forall_congr' fun u => forall_congr' fun hu => by
      rw [ball u ⟨hr.1.trans hu.1,hu.2.trans hv.2⟩]
  refine ⟨Wiener_brownian,?_,?_,?_⟩
  · intro r hr
    rw [ball r hr]
    exact s₀.balls r hr
  · intro v hv r hr y
    rw [sets v hv r hr y]
    exact s₀.event v hv r hr y
  · intro v hv r hr
    simp_rw [sets v hv r hr]
    exact s₀.borel v hv r hr

#print axioms window_survival_eq
#print axioms read_centered
#print axioms initial_read
#print axioms real_calendar_cut
end DS5.RealRows
