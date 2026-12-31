import Unified.Local19.AmplitudeIntegral

/- Uniform error on entire positive panels, including their endpoints. -/
noncomputable section
namespace SHEUnified.R1
open Unified.Local19
set_option maxRecDepth 4096
attribute [local irreducible] polyTransform

def panelSup (p : Panel) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun v => |f v - p.apply f v|) '' p.interval)

/-- The supremum is attained. A strict inequality at every point
    alone would not give a strict upper bound on the supremum. -/
theorem panel_error_max (p : Panel) (f : ℝ → ℝ) (hf : ContinuousOn f p.interval) :
    (∃ v ∈ p.interval, |f v - p.apply f v| = panelSup p f) ∧
    ∀ v ∈ p.interval, |f v - p.apply f v| ≤ panelSup p f := by
  have hi : IsCompact p.interval := isCompact_Icc
  have hn : p.interval.Nonempty := Set.nonempty_Icc.mpr p.lt.le
  have hp : Continuous (p.apply f) :=
    (interpolant p.lo p.hi (f ∘ p.point)).continuous
  have hc : ContinuousOn (fun v => |f v - p.apply f v|) p.interval :=
    (hf.sub hp.continuousOn).abs
  have hk := hi.image_of_continuousOn hc
  exact ⟨hk.sSup_mem (hn.image _), fun v hv => le_csSup hk.bddAbove ⟨v, hv, rfl⟩⟩

private theorem amplitude_cont {p : Panel} {f : ℝ → ℝ} {M : ℝ}
    (hd : AmplitudeDiscs p f M) : ContinuousOn f p.interval := by
  rcases hd with ⟨hl, _, h⟩ | ⟨_, h⟩
  · exact h.continuousOn (by positivity)
  · exact h.continuousOn (by norm_num)

/-- The strict sup-norm bound for the actual transform, on each of the
    55 panels. No analytic-extension or continuity hypothesis remains. -/
theorem amplitude_panel_sup (c : Fin 20 → ℝ) (r : Fin 55) {x β M : ℝ}
    (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hc : ∀ i, |c i| ≤ M) :
    (0 < M → panelSup (positivePanel r) (polyTransform c x β) < 7 / 10^14 * M) ∧
    (M = 0 → panelSup (positivePanel r) (polyTransform c x β) = 0 ∧
      ∀ v ∈ (positivePanel r).interval, polyTransform c x β v =
        (positivePanel r).apply (polyTransform c x β) v) := by
  have hd := polyTransform_amplitude c r hc hx hy
  have hn : (positivePanel r).n = 22 := rfl
  obtain ⟨⟨v, hv, he⟩, _⟩ := panel_error_max _ _ (amplitude_cont hd)
  rw [← he]
  refine ⟨fun hM => amplitude_error_strict hn hM hd hv, ?_⟩
  intro hM
  subst M
  refine ⟨?_, fun w hw => amplitude_error_zero hn hd hw⟩
  rw [amplitude_error_zero hn hd hv, sub_self, abs_zero]

/-- A single strict margin works across all positive panels and all v
    for the same controls and parameters. -/
theorem amplitude_uniform (c : Fin 20 → ℝ) {x β M : ℝ}
    (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hc : ∀ i, |c i| ≤ M) (hM : 0 < M) :
    ∃ E < 7 / 10^14 * M, ∀ r : Fin 55, ∀ v ∈ (positivePanel r).interval,
      |polyTransform c x β v - (positivePanel r).apply (polyTransform c x β) v| ≤ E := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin 55 => panelSup (positivePanel r) (polyTransform c x β))
    Finset.univ_nonempty
  refine ⟨_, (amplitude_panel_sup c j hx hy hc).1 hM, ?_⟩
  intro r v hv
  have hd := polyTransform_amplitude c r hc hx hy
  exact ((panel_error_max _ _ (amplitude_cont hd)).2 v hv).trans (hj r (Finset.mem_univ _))

end SHEUnified.R1
end
