import Unified.Local17.PositiveBoxes
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Pass from a discrete physical eigenfunction to half-scale without
assuming the composed scalar integrals exist. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def full (K : Law) (k s : ℝ) := (K (1-s).toNNReal).map (focus s k 0)

variable {K : Law} {k b θ r : ℝ} {F : State → ℝ}

theorem full_read {Φ : FM → ℝ} (mf : Measurable Φ) (s : ℝ) (μ : FM) :
    act (full K k s) Φ μ = readQ K focus k s Φ μ := by
  rw [act, full, Kernel.map_apply _ (focus_meas _ _ _),
    integral_map (focus_meas _ _ _).aemeasurable mf.aestronglyMeasurable]
  rfl

theorem full_integrable (lim : discreteLimit K k b r θ F) {s : ℝ}
    (hs : 0 < s) (μ : FM) (law : heatRead K s μ) :
    Integrable (restoreZero 0 F) (full K k s μ) := by
  obtain ⟨_,_,_,_,_,eig,mf,_⟩ := lim
  let Q := K (1-s).toNNReal μ
  let _ : IsProbabilityMeasure Q := ⟨law.1⟩
  have major : Integrable (fun ν => 1 + s ^ (-k) * moment ν (s*128)) Q :=
    (integrable_const (1:ℝ)).add (law.2.1.const_mul _)
  rw [full, Kernel.map_apply _ (focus_meas _ _ _)]
  apply (integrable_map_measure mf.aestronglyMeasurable (focus_meas _ _ _).aemeasurable).mpr
  apply major.mono' (mf.comp (focus_meas _ _ _)).aestronglyMeasurable
  refine ae_of_all _ fun ν => ?_
  simp only [Function.comp_apply, ← focus_moment hs ν k]
  generalize focus s k 0 ν = ξ
  by_cases hz : ξ = 0
  · simp [hz]
  let x : State := ⟨ξ,hz⟩
  change ‖restoreZero 0 F x.val‖ ≤ 1 + Y x
  rw [restoreZero_val, Real.norm_of_nonneg (eig x).1]
  refine (eig x).2.1.trans ((weight_le yp zn (1/4) 8 x).trans ?_)
  rcases le_total (Y x) 1 with h|h
  · exact (Real.rpow_le_one (yp x).le h (by norm_num : (0:ℝ) ≤ 1/4)).trans
      (le_add_of_nonneg_right (yp x).le)
  · exact ((Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)

def scaleLaw (K : Law) (k : ℝ) : Prop :=
  ∀ c ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) 1, full K k s ∘ₖ full K k c = full K k (c*s)

theorem full_comp (lim : discreteLimit K k b r θ F) (sem : scaleLaw K k)
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (c : ℝ) (hc : c ∈ Ioc (0:ℝ) 1) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
    Integrable (act (full K k s) (restoreZero 0 F)) (full K k c μ) ∧
    act (full K k c) (act (full K k s) (restoreZero 0 F)) μ =
      act (full K k (c*s)) (restoreZero 0 F) μ := by
  have hcs : c*s ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos hc.1 hs.1, (mul_le_of_le_one_left hs.1.le hc.2).trans hs.2⟩
  have i : Integrable (restoreZero 0 F) ((full K k s ∘ₖ full K k c) μ) := by
    rw [sem c hc s hs]
    exact full_integrable lim hcs.1 μ (law _ hcs μ)
  refine ⟨i.integral_comp, ?_⟩
  rw [← sem c hc s hs]
  exact (Kernel.integral_comp i).symm

@[simp] theorem focus_one (k : ℝ) (μ : FM) : focus 1 k 0 μ = μ := by
  apply Subtype.ext
  change ENNReal.ofReal ((1:ℝ) ^ (-k-1/2)) •
    (μ : Measure ℝ).map (fun z => (z-0)/Real.sqrt 1) = (μ : Measure ℝ)
  simp [Measure.map_id']

theorem physical_half {m : ℕ} {ρ : ℝ} (hm : 0 < m)
    (lim : discreteLimit K k ((1/2:ℝ)^m) (((1/2:ℝ)^m)^ρ) θ F)
    (pos : positiveBoxes (restoreZero 0 F)) (ini : ∀ μ, K 0 μ = Measure.dirac μ)
    (sem : scaleLaw K k) (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ) :
    let H := dyadicSum (readQ K focus k) (restoreZero 0 F) ((1/2:ℝ)^ρ) m
    positiveBoxes H ∧ ∀ μ, readQ K focus k (1/2) H μ = (1/2:ℝ)^ρ * H μ := by
  have comp := full_comp lim sem law
  obtain ⟨_,_,_,_,_,eig,mf,_,rel⟩ := lim
  let Φ := restoreZero 0 F
  have ident (μ) : readQ K focus k 1 Φ μ = Φ μ := by
    simp only [readQ, sub_self, Real.toNNReal_zero, ini, focus_one]
    exact integral_dirac' Φ μ mf.stronglyMeasurable
  have hp (μ) : 0 ≤ Φ μ := by
    by_cases h : μ = 0
    · simp [Φ,h]
    · exact (eig ⟨μ,h⟩).1.trans_eq (restoreZero_val F ⟨μ,h⟩).symm
  have e (s) : act (full K k s) Φ = readQ K focus k s Φ := funext (full_read mf s)
  constructor
  · intro L hL
    obtain ⟨δ,hδ,low⟩ := pos L hL
    exact ⟨δ,hδ,fun ν hν => (low ν hν).trans
      (dyadic_dominates hm (by positivity) ident hp ν)⟩
  · refine half_scale_eigen ρ ident ?_ ?_ rel
    · intro μ c s hc hs
      have a := (comp c hc s hs μ).2
      rw [full_read (measurable_act mf), full_read mf, e s] at a
      exact a
    · intro i _ μ
      have a := (comp (1/2) (by constructor <;> norm_num) ((1/2)^i)
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ μ).1
      rw [e _, full, Kernel.map_apply _ (focus_meas _ _ _)] at a
      have mq : Measurable (readQ K focus k ((1/2:ℝ)^i) Φ) := by
        rw [← e]
        exact measurable_act mf
      exact (integrable_map_measure mq.aestronglyMeasurable
        (focus_meas _ _ _).aemeasurable).mp a

end Unified.Local17.Physical
