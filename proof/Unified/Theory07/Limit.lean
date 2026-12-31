import Unified.Theory07.Convergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07
variable {ℓ s M : ℝ} {u : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

/-- Local weak testing. No uniform tightness of the inputs is presupposed. -/
def TestsTo (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ w : ℝ → ℝ, Integrable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
    Tendsto (fun n => ∫ x, w x * u n x) atTop (𝓝 (∫ x, w x * g x))

theorem profile_limit (hl : 0 < ℓ) (hs : 0 < s) (hp : 0 < M)
    (hub : ∀ k, Density k → energy ℓ s k ≤ M) (hu : ∀ n, Density (u n))
    (he : Tendsto (fun n => energy ℓ s (u n)) atTop (𝓝 M))
    (hf : ∀ x, Tendsto (fun n => potential ℓ (u n) x) atTop (𝓝 (f x))) :
    TestsTo u (fun x => max (f x - M) 0 / s) := by
  let v := fun n => profile ℓ s M (u n)
  have hv (n) : Trial s (v n) := (profile_trial hl hs hp (hu n)).1
  intro w wi wn wb
  have hgap := weighted_gap hs hu hv (residual_limit hl hs hp hub hu he) wi wn wb
  have ht : Tendsto (fun n => ∫ x, w x * v n x) atTop
      (𝓝 (∫ x, w x * (max (f x-M) 0 / s))) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n x => w x * v n x)
      (f := fun x => w x * (max (f x-M) 0 / s)) (fun x => w x / s)
      (fun n => wi.aestronglyMeasurable.mul (hv n).integrable.aestronglyMeasurable)
      (wi.div_const s) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      have hb := (hv n).cap x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wn x) ((hv n).nonneg x)),le_div_iff₀ hs]
      nlinarith [mul_le_mul_of_nonneg_left hb (wn x)]
    · refine Eventually.of_forall fun x => ?_
      exact ((((hf x).sub_const M).max tendsto_const_nhds).div_const s).const_mul (w x)
  simpa only [Pi.sub_apply,sub_sub_cancel,sub_zero] using ht.sub hgap

theorem TestsTo.potential (ht : TestsTo u g) (hl : 0 < ℓ)
    (hf : ∀ x, Tendsto (fun n => potential ℓ (u n) x) atTop (𝓝 (f x))) :
    f = potential ℓ g := by
  funext x
  apply tendsto_nhds_unique (hf x)
  exact ht _ (kernel_L1 hl x) (fun y => (exp_pos _).le) (fun y =>
    (le_abs_self _).trans (by simpa only [norm_eq_abs] using kernel_norm hl x y))

theorem TestsTo.mass (ht : TestsTo u g) (hu : ∀ n, Density (u n))
    (hc : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    Integrable g ∧ (∫ x, g x) ≤ 1 := by
  have bound (r : ℝ) : (∫ x in Icc (-r) r, g x) ≤ 1 := by
    let E := Icc (-r) r
    let w := E.indicator (fun _ => (1:ℝ))
    have he : MeasurableSet E := measurableSet_Icc
    have wi : Integrable w := (integrable_indicator_iff he).mpr
      (integrableOn_const isCompact_Icc.measure_ne_top)
    have wn : ∀ x, 0 ≤ w x := fun x => by by_cases hx : x ∈ E <;> simp [w,hx]
    have wb : ∀ x, w x ≤ 1 := fun x => by by_cases hx : x ∈ E <;> simp [w,hx]
    have eq : (fun x => w x * g x) = E.indicator g := by
      funext x
      by_cases hx : x ∈ E <;> simp [w,hx]
    have h := ht w wi wn wb
    rw [eq,integral_indicator he] at h
    refine le_of_tendsto h (Eventually.of_forall fun n => ?_)
    have hi := (hu n).integrable.bdd_mul wi.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun x => by rw [norm_eq_abs,abs_of_nonneg (wn x)]; exact wb x)
    refine (integral_mono_ae hi (hu n).integrable ?_).trans (hu n).mass.le
    filter_upwards [(hu n).nonneg] with x hx using mul_le_of_le_one_left hx (wb x)
  have cover : AECover volume atTop (fun r : ℝ => Icc (-r) r) :=
    aecover_Icc tendsto_neg_atTop_atBot tendsto_id
  have hi := cover.integrable_of_integral_bounded_of_nonneg_ae (f := g) 1
    (fun _ => hc.integrableOn_Icc) (Eventually.of_forall hn) (Eventually.of_forall bound)
  exact ⟨hi,le_of_tendsto (cover.integral_tendsto_of_countably_generated hi)
    (Eventually.of_forall bound)⟩

/-- A nonvanishing subsequential limit satisfies the Euler equation at the
original supremum even before we know that its mass is one. -/
theorem subprobability_limit (hl : 0 < ℓ) (hs : 0 < s) (hu : s < 2/ℓ) :
    ∃ (M : ℝ) (g : ℝ → ℝ), 0 < M ∧ (∀ k, Density k → energy ℓ s k ≤ M) ∧
      Trial s g ∧ 0 < (∫ x, g x) ∧ (∫ x, g x) ≤ 1 ∧ g = profile ℓ s M g := by
  obtain ⟨M,hp,_,hub,u,hd,he,h0⟩ := centered_sequence hl hs hu
  obtain ⟨φ,hφ,f,hf,hlim⟩ := potential_subsequence hl hd
  let g := fun x => max (f x-M) 0 / s
  have ht : TestsTo (u ∘ φ) g := profile_limit hl hs hp hub (fun n => hd (φ n))
    (he.comp hφ.tendsto_atTop) hlim
  have hpot := ht.potential hl hlim
  have hc : Continuous g := ((hf.sub continuous_const).max continuous_const).div_const _
  have hn : ∀ x, 0 ≤ g x := fun x => div_nonneg (le_max_right _ _) hs.le
  obtain ⟨hi,hm⟩ := ht.mass (fun n => hd (φ n)) hc hn
  have hpos : 0 < ∫ x, g x := by
    by_contra h
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) hi).mp
      (le_antisymm (le_of_not_gt h) (integral_nonneg hn))
    have hz' : potential ℓ g 0 = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      simp [show g x = 0 from hx]
    have hb := ge_of_tendsto (hlim 0) (hφ.tendsto_atTop.eventually h0)
    rw [hpot,hz'] at hb
    linarith
  have hcap (x : ℝ) : s*g x ≤ 1 := by
    have hx : f x ≤ 1 := le_of_tendsto (hlim x)
      (Eventually.of_forall fun n => (potential_bounds hl (hd (φ n)) x).2)
    unfold g
    rw [mul_div_cancel₀ _ hs.ne']
    exact max_le (by linarith) zero_le_one
  refine ⟨M,g,hp,hub,⟨hi,hn,hcap⟩,hpos,hm,?_⟩
  funext x
  change max (f x-M) 0 / s = max (potential ℓ g x-M) 0 / s
  rw [hpot]

#print axioms profile_limit
#print axioms TestsTo.potential
#print axioms TestsTo.mass
#print axioms subprobability_limit
#check subprobability_limit
end Unified.Theory07
