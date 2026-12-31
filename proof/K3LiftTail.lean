import K3JumpDom
open ProbabilityTheory
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped ENNReal NNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable


open Unified Unified.Stable Unified.Tail Group13.Band SHEClosed.Actual.Tight Cut
open scoped InnerProductSpace
theorem restricted_tail {k M τ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ M) (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ (Ω : Type*) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous] (E : Set Ω) (δ : ℝ≥0) (_ : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2))

      (X : ℝ≥0 → Ω → State) (J : ℝ≥0 → Ω → ℝ)
      {a : Index} {S : Set Point} (D : Restricted a S Q F) (T : ℝ≥0)
      (H : ℝ≥0 → Ω → ℝ → ℝ),
      Pred F H → (∀ᵐ w ∂Q, clock a.val 0 T H w ≠ ∞) → D.IsJump rb H 0 T J →
      MeasurableSet[F 0] E → Measurable (X 0) → Measurable (X δ) →
      (∀ᵐ ω ∂Q.restrict E, heatMoment (X 0 ω) 128 ≤ M) →
      (∀ s ≤ δ, ∀ᵐ w ∂Q, heatMoment (X s w) (128-127*(δ:ℝ)-s) ≤
         heatMoment (X 0 w) (128-127*(δ:ℝ)) + J s w) →
      Q ({ω | R < zoomY δ k (X δ ω)} ∩ E) ≤ ENNReal.ofReal τ * Q E := by

  obtain ⟨R,rp,h⟩ := backward_tail hk hm ht
  refine ⟨R,rp,?_⟩
  intro Ω m Q _ F _ _ E δ hd X J a S D T H ph hc j me mx my start dom
  let V := cloudLaw a
  let π := orig Q V
  let P := law Q V
  let G := lifted Q V F (history a)
  have mp := orig_mp Q V
  have he := orig_past Q V F (history a) 0 me
  have l := j.lift ph hc
  have e := l.2.2 ()
  obtain ⟨z,σ,ls,hm⟩ := jump_local e
  simp only [rb_one, Real.inner_apply,one_mul] at z hm
  have st : ∀ᵐ w ∂P.restrict (π ⁻¹' E), heatMoment (X 0 (π w)) 128 ≤ M := by
    rw [ae_restrict_iff' (G.le _ _ he)]
    exact mp.quasiMeasurePreserving.ae (ae_restrict_iff' (F.le 0 _ me) |>.mp start)
  have rc : ∀ᵐ w ∂P, ∀ s, Tendsto (fun r => J r (π w)) (𝓝[>] s) (𝓝 (J s (π w))) :=
    ae_of_all _ fun w s => (l.2.1 w).isRightContinuous s
  have bd := (h _ P G (π ⁻¹' E) δ hd (fun t w => X t (π w)) (fun t w => J t (π w))
    σ he (mx.comp mp.measurable) (my.comp mp.measurable) st z rc ls hm
    (fun s hs => mp.quasiMeasurePreserving.ae (dom s hs))).2
  rw [← orig_outer Q V ({ω | R < zoomY δ k (X δ ω)} ∩ E),← orig_outer Q V E]
  exact bd
#print axioms restricted_tail
end SHEUnified.K3.Physical