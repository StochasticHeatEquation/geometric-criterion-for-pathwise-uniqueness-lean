import TQZSupport

/-! Pointwise identification with the unchanged coefficients of the original
adjoint. In particular no extra law, stopping or spectral bound appears. -/
noncomputable section
open MeasureTheory Set Filter Gen.Par.Physical
open scoped Topology ContDiff NNReal
namespace Unified.QuantZoom

variable {φ : ℝ → ℝ} {d a : ℝ}

theorem fixed_coeff_l1 {U : Type*} [MeasurableSpace U] (Q : Measure U) [IsFiniteMeasure Q]
    (Y : U → Axes) (hY : Measurable Y) (τ : ℝ)
    (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) :
    Integrable (testA τ φ ∘ Y) Q ∧ Integrable (testB φ ∘ Y) Q ∧
      Integrable (testF φ ∘ Y) Q := by
  obtain ⟨ca,cb,cf⟩ := fixed_coeff_continuous τ hf hd hs
  obtain ⟨C,_,bd⟩ := fixed_coeff_bounds τ hf hd hs
  exact ⟨Integrable.of_bound (ca.measurable.comp hY).aestronglyMeasurable C
      (ae_of_all _ fun y => (bd (Y y)).1),
    Integrable.of_bound (cb.measurable.comp hY).aestronglyMeasurable C
      (ae_of_all _ fun y => (bd (Y y)).2.1),
    Integrable.of_bound (cf.measurable.comp hY).aestronglyMeasurable C
      (ae_of_all _ fun y => (bd (Y y)).2.2)⟩

variable {Ω : Type}

def fixed_axes (p : Point Ω) : Axes := (p.2.2, p.1.1, p.2.1)

theorem fixed_coeff_exact (a τ : ℝ) (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2)
    (p : Point Ω) :
    ca a τ (tensor12 φ) (tensorH12 φ) p = testA τ φ (fixed_axes p) ∧
    cb a (tensorT12 φ) p = testB φ (fixed_axes p) ∧
    cc a (tensorXX12 φ) p = testF φ (fixed_axes p) := by
  by_cases h : 0 < p.2.2
  · simp only [ca, cb, cc, atH, posH, ite_eq_left h, lift, fixed_axes, testA, testB, testF,
      tensor12, tensorH12, tensorT12, tensorXX12, and_self]
  have he : p.2.2 ∉ Icc d 2 := fun hp => h (hd.trans_le hp.1)
  obtain ⟨e,e'⟩ := fixed_scale_out hs he
  simp [ca, cb, cc, lift, fixed_axes, testA, testB, testF,
    tensor12, tensorH12, tensorT12, tensorXX12, e, e']

theorem fixed_physical_bound (τ : ℝ) (hf : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} (a : ℝ) (p : Point Ω),
      ‖ca a τ (tensor12 φ) (tensorH12 φ) p‖ ≤ C ∧
      ‖cb a (tensorT12 φ) p‖ ≤ C ∧ ‖cc a (tensorXX12 φ) p‖ ≤ C := by
  obtain ⟨C,hC,bd⟩ := fixed_coeff_bounds τ hf hd hs
  refine ⟨C,hC,fun a p => ?_⟩
  obtain ⟨ea,eb,ec⟩ := fixed_coeff_exact a τ hd hs p
  rw [ea,eb,ec]
  exact bd _

variable [MeasurableSpace Ω]

theorem fixed_physical_l1 (a τ : ℝ) (hf : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2)
    (D : Measure (Point Ω)) [IsFiniteMeasure D] :
    Integrable (ca a τ (tensor12 φ) (tensorH12 φ)) D ∧
    Integrable (cb a (tensorT12 φ)) D ∧ Integrable (cc a (tensorXX12 φ)) D := by
  have hm : Measurable (fixed_axes (Ω := Ω)) :=
    measurable_snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)
  obtain ⟨ia,ib,ic⟩ := fixed_coeff_l1 D _ hm τ hf hd hs
  exact ⟨ia.congr (ae_of_all _ fun p => (fixed_coeff_exact a τ hd hs p).1.symm),
    ib.congr (ae_of_all _ fun p => (fixed_coeff_exact a τ hd hs p).2.1.symm),
    ic.congr (ae_of_all _ fun p => (fixed_coeff_exact a τ hd hs p).2.2.symm)⟩

theorem fixed_box_l1 (Q : Measure Ω) [IsProbabilityMeasure Q] (a τ : ℝ)
    (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) :
    Integrable (ca a τ (tensor12 φ) (tensorH12 φ)) (boxVol Q 4 1 a 2) ∧
    Integrable (cb a (tensorT12 φ)) (boxVol Q 4 1 a 2) ∧
    Integrable (cc a (tensorXX12 φ)) (boxVol Q 4 1 a 2) :=
  fixed_physical_l1 a τ hf hd hs _

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.fixed_coeff_l1
#print axioms Unified.QuantZoom.fixed_axes
#print axioms Unified.QuantZoom.fixed_coeff_exact
#print axioms Unified.QuantZoom.fixed_physical_bound
#print axioms Unified.QuantZoom.fixed_physical_l1
#print axioms Unified.QuantZoom.fixed_box_l1
