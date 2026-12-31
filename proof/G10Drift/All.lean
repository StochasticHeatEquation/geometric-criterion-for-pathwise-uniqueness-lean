import G10Drift.Estimates
import Unified.Local18.BandDecay

/-! Main kernel theorem: choose the step threshold solely from D.
The second conclusion is independent of this threshold. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment moment_zero
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12.Drift
namespace SHEUnified.Group10Drift
variable {K : Law} {k b s D l m C : ℝ}

variable {γ B : ℝ}

/-- Physical closed event at 1-b. The exponential rate works also for zero input. -/
theorem exponential_down (hK : KernelData K k) (g : 0 ≤ γ ∧ γ < 1)
    (p : 0 ≤ B) (bands : CenteredBands K k γ B) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ∈ Ioo (0:ℝ) 1, ∀ μ : FM,
      lowerEvent K b μ ≤ 2 * Real.exp (-a * moment μ 1 ^ (1-γ)) := by
  have : ∀ t, IsMarkovKernel (K t) := hK.markov
  refine ⟨Local18.bandRate B,Local18.bandRate_pos p,?_⟩
  intro b hb μ
  have q : lowerEvent K b μ ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  by_cases e : μ = 0
  · rw [e,moment_zero,Real.zero_rpow (sub_pos.mpr g.2).ne',mul_zero,Real.exp_zero,mul_one]
    rw [e] at q
    exact q.trans (by norm_num)
  exact Local18.band_decay p g.1 g.2 (moment_pos ⟨μ,e⟩ zero_lt_one) q
    (physical_bands hK.scale bands hb μ e)

def GoodStep (D b : ℝ) : Prop :=
  b ∈ Ioo (0:ℝ) 1 ∧ b ≤ 1/1024 ∧ 8192 * Real.sqrt D * b < 1 ∧
    1+(D-1)*b ∈ Icc (1:ℝ) 64 ∧ 1+(2*D-1)*b ∈ Icc (1:ℝ) D

theorem all_small (hd : 128 ≤ D) :
    ∃ b₀ ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) b₀, GoodStep D b := by
  obtain ⟨d,hd',u,t,q,r⟩ := choose_scale hd
  refine ⟨d,hd',fun b hb => ⟨⟨hb.1,hb.2.trans_lt hd'.2⟩,hb.2.trans u,
    (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans_lt t,?_,?_⟩⟩
  · have l : 0 ≤ D-1 := by linarith
    exact ⟨le_add_of_nonneg_right (mul_nonneg l hb.1.le),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.2 l)).trans q.2⟩
  · have l : 0 ≤ 2*D-1 := by linarith
    exact ⟨le_add_of_nonneg_right (mul_nonneg l hb.1.le),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.2 l)).trans r.2⟩

def Step (K : Law) (k D b : ℝ) : Prop :=
  ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
    ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable (W D l m) (full K k s μ)) ∧
      (∀ s ∈ Icc b 1, ∀ μ, act (full K k s) (W D l m) μ ≤ C * W D l m μ) ∧
      ∀ μ, act (full K k b) (W D l m) μ ≤
        b^(3/2:ℝ) * W D l m μ + (region M).indicator (fun _ => C) μ

def Outside (K : Law) (k D : ℝ) : Prop :=
  ∀ b ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ μ : FM,
    Integrable (tailTest D R) (full K k b μ) ∧
    0 ≤ act (full K k b) (tailTest D R) μ ∧
    act (full K k b) (tailTest D R) μ ≤ ε * moment μ D

theorem step_at (hK : KernelData K k) (source : Physical64 K)
    (unit : UnitBound K) (hd : 128 ≤ D) (gs : GoodStep D s) : Step K k D s := by
  obtain ⟨hs,us,tiny,h₁,h₂⟩ := gs
  obtain ⟨B,_,tail⟩ := drop64 hK source
  have d1 : 1 ≤ D := by linarith
  have uc : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  obtain ⟨R,hr,cut⟩ := choose_R (speed hs.1 us hK.half d1 tiny) B
  obtain ⟨M,pm,low⟩ := bounded_region hK unit hd hs h₁ h₂ hr
  obtain ⟨T,pt,short⟩ := short_all hK source d1 hs
  let L := 1 + s^(-k) * (Real.sqrt 128 * M)
  refine ⟨M,max T L,pm,pt.trans (le_max_left _ _),?_⟩
  intro l hl m hm
  have wp (μ : FM) : 0 ≤ W D l m μ :=
    weight_nn (tail_nonneg μ D) (tail_nonneg μ 1) _ _
  refine ⟨fun t ht μ => intW hK (by linarith) hl (by linarith [hm.1]) ht μ,
    fun t ht μ => (short l hl m hm t ht μ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (wp μ)),?_⟩
  intro μ
  by_cases hin : μ ∈ region M
  · rw [indicator_of_mem hin]
    exact (box_cost hK hd hs h₁ hin hl hm).trans ((le_max_right T L).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hs.1.le _) (wp μ))))
  rw [indicator_of_notMem hin,add_zero]
  rcases le_or_gt (moment μ 1) R with h|h
  · exact low μ hin h l hl m hm
  have hz := hr.trans h.le
  exact (large_read hK d1 uc μ hz hl hm (tail s uc μ hz)).trans
    (mul_le_mul_of_nonneg_right (cut _ h) (wp μ))

theorem zoom_weight_drift (hd : 128 ≤ D) :
    ∃ b₀ ∈ Ioo (0:ℝ) 1, ∀ (K : Law) (k γ B : ℝ),
      KernelData K k → UnitBound K → 0 ≤ γ ∧ γ < 1 → 0 ≤ B → CenteredBands K k γ B →
      (∀ b ∈ Ioc (0:ℝ) b₀, Step K k D b) ∧ Outside K k D := by
  obtain ⟨b₀,hb₀,small⟩ := all_small hd
  refine ⟨b₀,hb₀,?_⟩
  intro K k γ B hK unit g p input
  obtain ⟨a,ha,down⟩ := exponential_down hK g p input
  have src := of_bridge ha (by norm_num : (0:ℝ) ≤ 2) g.2 down
  exact ⟨fun b hb => step_at hK src unit hd (small _ hb),
    fun b hb _ he => strict_tail hK (by linarith) hb he⟩

end SHEUnified.Group10Drift
end

#check SHEUnified.Group10Drift.exponential_down
#print axioms SHEUnified.Group10Drift.exponential_down
#check SHEUnified.Group10Drift.GoodStep
#print axioms SHEUnified.Group10Drift.GoodStep
#check SHEUnified.Group10Drift.all_small
#print axioms SHEUnified.Group10Drift.all_small
#check SHEUnified.Group10Drift.Step
#print axioms SHEUnified.Group10Drift.Step
#check SHEUnified.Group10Drift.Outside
#print axioms SHEUnified.Group10Drift.Outside
#check SHEUnified.Group10Drift.step_at
#print axioms SHEUnified.Group10Drift.step_at
#check SHEUnified.Group10Drift.zoom_weight_drift
#print axioms SHEUnified.Group10Drift.zoom_weight_drift
