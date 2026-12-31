import Joint.Reduced
import SHEClosed.Conditional.Recovery

open MeasureTheory Filter Set Unified SHEClosed.Conditional
open scoped Topology NNReal CompactlySupported
namespace SHEClosed.Joint
variable {ι Ω : Type*} [Countable ι] {F : ι → C_c(ℝ, ℝ)} [m : MeasurableSpace Ω]

/-- The fixed-time continuous density clause is separate. No candidate
measure-valued process occurs among the inputs. -/
theorem recover_left (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (hd : DenseTests F) (v : Ω → ℝ≥0 → FiniteMeasure ℝ)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → ι → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω)) (hy : ∀ i, ∀ᵐ ω ∂P, IsCadlag (Y ω i))
    (hmv : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (v ω s.toNNReal).toMeasure.real univ = M ω s.toNNReal)
    (hyv : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, F i x ∂(v ω s.toNNReal)) = Y ω i s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ i t, Measurable[G t] (fun ω => Y ω i t))
    (c : ℕ → ι) (hc : ∀ n y, ‖F (c n) y‖ ≤ 1)
    (hone : ∀ y, Tendsto (fun n => F (c n) y) atTop (𝓝 1))
    (control : CutoffControl P (fun n ω => Y ω (c n)) M)
    (μ : FiniteMeasure ℝ) (α : ℝ) (u : Paths.Field Ω)
    (hi : ∀ i, ∀ᵐ ω ∂P, Y ω i 0 = ∫ x, F i x ∂μ)
    (hg : α = 2 → ∀ᵐ ω ∂P, Continuous (M ω) ∧ ∀ i, Continuous (Y ω i))
    (hv : Measurable (fun p : Ω × ℝ => v p.1 p.2.toNNReal))
    (hdens : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (v p.1 p.2.toNNReal : Measure ℝ) = Paths.densityMeasure (u p.2.toNNReal p.1)) :
    ∃ X : Paths.Process Ω, Adapted G X ∧ (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ᵐ ω ∂P, ExactPath F (M ω) (Y ω) (v ω) (fun t => X t ω)) ∧
      Paths.RepresentsLeft P X u ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z u → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  obtain ⟨X,hx,hc,he⟩ := recover_adapted P G hd v M Y hm hy hmv hyv ham hay c hc hone control
  have ha : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := Eventually.of_forall hc
  have hl : Paths.RepresentsLeft P X u := by
    apply (left_iff_current (fun _ => hx.measurable) ha).mpr
    have hp := recovered_product P X v (fun _ => hx.measurable) hc hv (he.mono fun _ h => h.density)
    filter_upwards [hp,hdens] with p h h' using by rwa [h]
  refine ⟨X,hx,?_,hc,?_,he,hl,fun _ hz hl' => Paths.indistinguishable_of_left ha hz hl hl'⟩
  · filter_upwards [he, ae_all_iff.mpr hi] with ω h h'
    exact hd.separates _ _ fun i => (h.tests 0 i).trans (h' i)
  · intro hα
    filter_upwards [he,hg hα] with ω h h' using h.continuous h'.1 h'.2

end SHEClosed.Joint
