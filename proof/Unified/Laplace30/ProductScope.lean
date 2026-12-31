import Unified.Laplace30.ShortReduced

/-! Only a restricted multiplicative inequality can be needed by the
two-start short bound. Truncate both starts before invoking it, then
pay an arbitrarily small additive error on the combined start. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1450000
variable {α γ L b : ℝ} {K : Set ℝ} {T : ℝ≥0}
  {P : Terminal} {r : Regularization α} {f : ℝ → ℝ}

theorem restriction_split (ν : State) (hk : MeasurableSet K) :
    ν.restrict K + ν.restrict Kᶜ = ν := by
  apply Subtype.ext
  exact Measure.restrict_add_restrict_compl hk

theorem restriction_add (μ ν : State) (K : Set ℝ) :
    (μ+ν).restrict K = μ.restrict K + ν.restrict K := by
  apply Subtype.ext
  exact Measure.restrict_add μ.toMeasure ν.toMeasure K

theorem restriction_supported (ν : State) (hk : MeasurableSet K) :
    (ν.restrict K) Kᶜ = 0 := by
  rw [FiniteMeasure.restrict_apply _ _ hk.compl]
  simp

theorem SchemeTerminal.truncate (hs : SchemeTerminal.{u} r γ T P)
    (ok : RootAux.Admissible α γ) (ht : 0 < T) (hf : Test f L) (μ : State)
    (hk : MeasurableSet K) (hb : 0 ≤ b) (h : ∀ x ∉ K, smooth T f x ≤ b) :
    value P f μ ≤ value P f (μ.restrict K) ∧
    value P f (μ.restrict K) - value P f μ ≤ b * mass μ := by
  obtain ⟨h₁,h₂⟩ := hs.delta_heat ok ht hf (μ.restrict K) (μ.restrict Kᶜ)
  unfold delta at h₁ h₂
  rw [restriction_split μ hk] at h₁ h₂
  exact ⟨sub_nonneg.mp h₁,h₂.trans (heat_outside hb f μ K hk h)⟩

theorem compact_decay {f : ℝ → ℝ} (hc : HasCompactSupport f) : UniformDecay {f} := by
  intro ε he
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isCompact.isBounded
  refine ⟨R+1,?_⟩
  rintro g (rfl : g = f) x hx
  by_contra! h
  have hx' := hR (subset_tsupport _ (show x ∈ Function.support _ from (he.trans h).ne'))
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx'
  linarith

def SmallProduct (P : Terminal) (L M : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Test f L → Continuous f → HasCompactSupport f →
  ∀ K : Set ℝ, IsCompact K → ∀ μ ν : State, μ Kᶜ = 0 → ν Kᶜ = 0 →
    0 < mass ν → mass ν < M →
    value P f μ * value P f ν ≤ value P f (μ+ν)

theorem SmallProduct.extend_starts {M : ℝ} (hp : SmallProduct P L M)
    (hs : SchemeTerminal.{u} r γ T P) (ok : RootAux.Admissible α γ) (ht : 0 < T)
    (hf : Test f L) (cf : Continuous f) (kf : HasCompactSupport f)
    (μ ν : State) (hn : mass ν < M) :
    value P f μ * value P f ν ≤ value P f (μ+ν) := by
  by_contra! bad
  let d := value P f μ * value P f ν - value P f (μ+ν)
  have hd : 0 < d := sub_pos.mpr bad
  let b := d / (mass (μ+ν)+1)
  have hb : 0 < b := div_pos hd (by linarith [mass_nonneg (μ+ν)])
  have hb' : b * (mass (μ+ν)+1) = d := div_mul_cancel₀ _ (by linarith [mass_nonneg (μ+ν)])
  obtain ⟨R,hR⟩ := smooth_decay (NNReal.coe_pos.mpr ht)
    (fun g (h : g ∈ ({f} : Set (ℝ → ℝ))) => (show g = f from h).symm ▸ hf)
    (compact_decay kf) b hb
  let K := Icc (-R) R
  have hk : MeasurableSet K := measurableSet_Icc
  have htr := fun ρ => hs.truncate ok ht hf ρ hk hb.le
    (fun x hx => hR f (mem_singleton _) x (le_of_not_ge fun h => hx (abs_le.mp h)))
  have hprod : value P f (μ.restrict K) * value P f (ν.restrict K) ≤
      value P f ((μ+ν).restrict K) := by
    rw [restriction_add]
    rcases (mass_nonneg (ν.restrict K)).eq_or_lt with hz | hz
    · have hn' : ν.restrict K = 0 := by
        rw [mass_eq] at hz
        exact (FiniteMeasure.mass_zero_iff _).mp (NNReal.coe_eq_zero.mp hz.symm)
      rw [hn',add_zero]
      let _ := hs.prob 0
      exact mul_le_of_le_one_right (value_nn _ _ _) (hf.value_le P 0)
    · exact hp f hf cf kf K isCompact_Icc _ _ (restriction_supported μ hk)
        (restriction_supported ν hk) hz ((mass_restrict_le ν K).trans_lt hn)
  have h₁ := (mul_le_mul (htr μ).1 (htr ν).1 (value_nn _ _ _) (value_nn _ _ _)).trans hprod
  have h₂ := (htr (μ+ν)).2
  unfold d at hb'
  linarith

end Unified.Laplace30
