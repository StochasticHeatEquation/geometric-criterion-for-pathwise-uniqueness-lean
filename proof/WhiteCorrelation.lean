import CellCovariance

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable [F.IsComplete P] [F.IsRightContinuous] {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ≥0}
    {X Y J K : ℝ≥0 → Ω → sites n → ℝ} {B L : ℝ → Ω → sites n → ℝ}
    {φ : State (sites n) → ℝ}

theorem seed_pair (hn : 0 < n) (μ : Measure ℝ) (s : ℝ) (g : sites n → ℝ) :
    (1/(n:ℝ)) * ∑ i, g i * (semigroup n s *ᵥ seed n μ) i =
      massPair s (fun i => μ.real (tile n i.val)) g := by
  simp only [massPair,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [semigroup,transition,transition,prob_symm (sites n) _ j i,seed]
  have hl : 0 < 1/(n:ℝ) := by positivity
  field_simp

theorem seed_delta (hn : 0 < n) (s : ℝ) (g : sites n → ℝ) :
    meshDiff g (semigroup n s *ᵥ seed n (μ+ν)) (semigroup n s *ᵥ seed n μ) =
      massPair s (fun i => ν.real (tile n i.val)) g := by
  simp only [meshDiff,mul_sub,Finset.sum_sub_distrib]
  rw [seed_pair hn,seed_pair hn,massPair,massPair,massPair,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [measureReal_def,add_apply,ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _)]
  ring

theorem white_covariance (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (a : ∀ T : ℝ, 0 ≤ T → SiteEquation W (μ+ν) T ξ γ X J)
    (b : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ Y K)
    (t : ℝ≥0) (g : sites n → ℝ) (hgn : ∀ i, 0 ≤ g i)
    (hf : Measurable φ) (hd : Antitone φ) {C : ℝ} (hc : ∀ y, ‖φ y‖ ≤ C) :
    Integrable (fun ω => meshDiff g (X t ω) (Y t ω) * φ (Y t ω)) P ∧
      (∫ ω, meshDiff g (X t ω) (Y t ω) * φ (Y t ω) ∂P) ≤
        massPair t (fun i => ν.real (tile n i.val)) g * ∫ ω, φ (Y t ω) ∂P := by
  obtain ⟨_,_,B,hx,_⟩ := given_reads hn t.coe_nonneg hξ hg hg' (a _ t.coe_nonneg)
  obtain ⟨_,_,L,hy,_⟩ := given_reads hn t.coe_nonneg hξ hg hg' (b _ t.coe_nonneg)
  let R := fun ω => φ (Y t ω)
  let m₀ := massPair t (fun i : sites n => ν.real (tile n i.val)) g
  let c := fun ω => meshDiff g (X t ω) (Y t ω)
  have h : DownRead P R (fun ω => c ω - m₀) := by
    have d (i j : sites n) := source_down hn hξ hg hg' a b hx hy i j hf hd hc
    have r := down_sum Finset.univ (fun i _ =>
      (down_sum Finset.univ (fun j _ => d i j)).scale (hgn i))
    refine (r.scale (show 0 ≤ 1/(n:ℝ) by positivity)).congr ?_
    filter_upwards [ae_all_iff.mpr (law_sum hx (t := t) le_rfl),
      ae_all_iff.mpr (law_sum hy (t := t) le_rfl)] with ω h₁ h₂
    dsimp only [m₀,c]
    rw [← seed_delta (μ := μ) hn]
    simp only [meshDiff,Finset.sum_sub_distrib,← h₁,← h₂]
    rw [← mul_sub,← Finset.sum_sub_distrib]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
    ring
  have mr : Integrable R P := Integrable.of_bound
    (hf.comp (cell_measurable _ _ (white_cell hn hξ hg hg' b) t)).aestronglyMeasurable C
    (ae_of_all _ fun _ => hc _)
  have ic : Integrable (fun ω => c ω * R ω) P := by
    refine (h.1.add (mr.const_mul m₀)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply,sub_mul,sub_add_cancel]
  have hs := h.2
  simp only [sub_mul] at hs
  rw [integral_sub ic (mr.const_mul m₀),integral_const_mul] at hs
  exact ⟨ic,sub_nonpos.mp hs⟩

theorem white_cell_sign (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (a : ∀ T : ℝ, 0 ≤ T → SiteEquation W (μ+ν) T ξ γ X J)
    (b : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ Y K) {T : ℝ} (ht : 0 ≤ T) :
    CellSign P ν T (X T.toNNReal) (Y T.toNNReal) := by
  intro g hgn φ hf hd hp hb
  obtain ⟨C,hC⟩ := hb
  have h := (white_covariance hn hξ hg hg' a b T.toNNReal g hgn hf hd (C := C)
    (fun y => by rw [Real.norm_of_nonneg (hp _)]; exact hC y)).2
  rw [Real.coe_toNNReal _ ht] at h
  exact h

open Couple
theorem white_continuum_closed {T : ℝ} {ν₀ ν : FiniteMeasure ℝ} {U V : Paths.Process Ω}
    {u v : Paths.Field Ω} (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : WhiteEquation W (shifted Set.univ ξ γ) (ν₀+ν) U u)
    (hv : WhiteEquation W (shifted Set.univ ξ γ) ν₀ V v)
    (g : ℝ →ᵇ ℝ) (hgn : ∀ x, 0 ≤ g x)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ ψ x) (hd : Decreases ψ) :
    Integrable (fun ω => increment g (U T.toNNReal ω) (V T.toNNReal ω) * ψ (V T.toNNReal ω)) P ∧
    (∫ ω, increment g (U T.toNNReal ω) (V T.toNNReal ω) * ψ (V T.toNNReal ω) ∂P) ≤
      (∫ y, ∫ x, heatKernel T (x-y) * g x ∂volume ∂ν.toMeasure) *
        ∫ ω, ψ (V T.toNNReal ω) ∂P := by
  refine white_continuum ht hξ hg hg' hu hv ?_ g hgn ψ hp hd
  intro k A B K L ha hb
  rw [FiniteMeasure.toMeasure_add] at ha
  exact white_cell_sign (Nat.succ_pos (k+1)) hξ hg hg' ha hb ht.le

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.white_covariance
#print axioms Unified.Theory12.DC30.white_covariance
#check Unified.Theory12.DC30.white_cell_sign
#print axioms Unified.Theory12.DC30.white_cell_sign
#check Unified.Theory12.DC30.white_continuum_closed
#print axioms Unified.Theory12.DC30.white_continuum_closed
