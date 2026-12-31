import Unified.Theory10.FieldGap

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}

def missing (δ : ℝ) (w : Point → ℝ) (p : Point) :=
  (Ioc 0 δ).indicator (fun _ => ‖w p‖ₑ ^ 2) p.2.2

theorem missing_zero (a : Index) {w : Point → ℝ} (hw : Measurable w)
    (hi : (∫⁻ p, ‖w p‖ₑ ^ 2 ∂intensity a) ≠ ∞)
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p, missing (ε n) w p ∂intensity a) atTop (𝓝 0) := by
  have e : (∫⁻ _ : Point, (0:ℝ≥0∞) ∂intensity a) = 0 := by simp
  rw [← e]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun p => ‖w p‖ₑ ^ 2)
    (.of_forall fun n => ?_) (.of_forall fun n => ae_of_all _ fun p => ?_) hi ?_
  · unfold missing indicator
    exact Measurable.ite (measurable_snd.snd measurableSet_Ioc)
      (hw.eNorm.pow_const (2:ℕ)) measurable_const
  · by_cases h : p.2.2 ∈ Ioc 0 (ε n) <;> simp [missing,h]
  filter_upwards with p
  apply tendsto_const_nhds.congr'
  by_cases hp : 0 < p.2.2
  · filter_upwards [he.eventually (gt_mem_nhds hp)] with n hn
    exact (indicator_of_notMem (show p.2.2 ∉ Ioc 0 (ε n) from
      fun h => (not_le.mpr hn) h.2) _).symm
  filter_upwards with n
  simp [missing,show p.2.2 ∉ Ioc 0 (ε n) from fun h => hp h.1]

variable {g v₀ : Ω → ℝ≥0 × ℝ → ℝ} {δ : ℝ}

omit m in
theorem band_point (hd : 0 ≤ δ) (ω : Ω) (p : Point) :
    cost (markPart S U (Ioc δ M) g (ω,p) - markPart S U (Ioc 0 M) v₀ (ω,p)) ≤
      ‖markPart S U (Ioc 0 M) (g - v₀) (ω,p)‖ₑ ^ 2 +
        missing δ (fun q => markPart S U (Ioc 0 M) v₀ (ω,q)) p := by
  refine (min_le_left _ _).trans ?_
  by_cases hp : p ∈ Ioc 0 S ×ˢ U ×ˢ Ioc 0 M
  · by_cases hz : δ < p.2.2
    · have h : p ∈ Ioc 0 S ×ˢ U ×ˢ Ioc δ M := ⟨hp.1,hp.2.1,hz,hp.2.2.2⟩
      refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      simp only [markPart,indicator_of_mem hp,indicator_of_mem h,Pi.sub_apply,mul_sub,le_refl]
    have h : p ∉ Ioc 0 S ×ˢ U ×ˢ Ioc δ M := fun h => hz h.2.2.1
    have hh : p.2.2 ∈ Ioc 0 δ := ⟨hp.2.2.1,le_of_not_gt hz⟩
    refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    simp only [markPart,indicator_of_notMem h,zero_sub,eNorm_neg,missing,indicator_of_mem hh,le_refl]
  have h : p ∉ Ioc 0 S ×ˢ U ×ˢ Ioc δ M := fun h =>
    hp ⟨h.1,h.2.1,hd.trans_lt h.2.2.1,h.2.2.2⟩
  simp [markPart,hp,h]

include hu hm in
omit m in
theorem band_clock (a : Index) (hd : 0 ≤ δ) (ω : Ω) (hg : Measurable (g ω))
    (hv : Measurable (v₀ ω)) :
    spent a (markPart S U (Ioc δ M) g - markPart S U (Ioc 0 M) v₀) ω S ≤
      second a M * (eLpNorm (g ω - v₀ ω) 2 (box S U)) ^ 2 +
        ∫⁻ p, missing δ (fun q => markPart S U (Ioc 0 M) v₀ (ω,q)) p ∂intensity a := by
  have h : Measurable (fun p => markPart S U (Ioc 0 M) (g - v₀) (ω,p)) := by
    exact (measurable_snd.snd.mul ((hg.sub hv).comp
      (measurable_fst.prodMk measurable_snd.fst))).indicator
        (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))
  unfold spent
  refine (setLIntegral_le_lintegral _ _).trans
    ((lintegral_mono (fun p => band_point (S := S) (M := M) (U := U)
      (g := g) (v₀ := v₀) hd ω p)).trans ?_)
  rw [lintegral_add_left (h.eNorm.pow_const (2 : ℕ)),lp_sq (hg.sub hv).aestronglyMeasurable]
  exact (congrArg (· + ∫⁻ p, missing δ (fun q => markPart S U (Ioc 0 M) v₀ (ω,q)) p ∂intensity a)
    (factor_square (S := S) hu hm a _ (hg.sub hv))).le

end Unified.Theory10
