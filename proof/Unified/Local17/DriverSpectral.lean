import Unified.Local17.UnitSpectral
import Unified.Local17.Driver26

/-! No off-box, intermediate-time, or seminorm contraction estimate
is assumed. The stronger single-time probability input is explicit. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {b k C : ℝ}

theorem driver_spectral [∀ t, IsMarkovKernel (K t)]
    (starts : ∀ μ : State, driverStart K b C μ.val) (hz : ∀ t, K t 0 = Measure.dirac 0)
    (z : scaling K k) (hk : 1/2 ≤ k)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K k b)
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hc : 0 ≤ C)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * readQ K focus k (b^n) wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  have h : b ∈ Ioo (0:ℝ) (1/16) := ⟨hb.1,by linarith [hb.2]⟩
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have all (μ : FM) : unitState K μ := by
    by_cases a : μ = 0
    · rw [a]
      exact absorbing_unit hz
    exact (starts ⟨μ,a⟩).1
  have law := heat_of_unit z (fun μ => (all μ).2.2) (fun μ => (all μ).1) b ⟨bi.1,bi.2.le⟩
  have tail : tail26 K b C := fun μ => (starts μ).2
  obtain ⟨R,hr,big⟩ := large_drift bi law (critical_scale hb hk) tail
  have old (μ : State) : startInput K b C μ.val :=
    ⟨(starts μ).1,tail26_short tail μ⟩
  refine unit_spectral old hz z (by linarith : 0 ≤ k) h hr ?_ ?_ surv vague access hc
    hB hd ph cover num events weights
  · intro μ high
    have e : rawWeight (1/4) 8 = wide :=
      (raw_restore (by norm_num : (0:ℝ)<1/4) 8).symm.trans restore_V
    rw [← e]
    exact big μ high (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨le_rfl,by norm_num⟩
  · intro u hu μ high
    have up : u ∈ Icc (1/8:ℝ) (3/8) := by
      simp only [mem_insert_iff,mem_singleton_iff] at hu
      rcases hu with rfl|rfl <;> norm_num [mem_Icc]
    have pu : 0 < u := by linarith [up.1]
    have e : rawWeight u 12 = wideAux u := (raw_restore pu 12).symm.trans (restore_aux pu)
    rw [← e]
    exact big μ high u up 12 ⟨by norm_num,le_rfl⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.driver_spectral
#print axioms Unified.Local17.Physical.driver_spectral
