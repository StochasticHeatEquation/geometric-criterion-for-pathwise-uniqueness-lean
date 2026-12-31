import SHEUnified.R1.Amplitude

/- Supremum norm on a closed interval. The operator estimate applies
   to every bounded real function, with no regularity at the nodes. -/
noncomputable section
namespace SHEUnified.R1
open Unified.Local19

def panelValues (p : Panel) : Set ℝ :=
  {z | ∃ f : ℝ → ℝ, (∀ t ∈ p.interval, |f t| ≤ 1) ∧ ∃ x ∈ p.interval, |p.apply f x| = z}

theorem panel_operator (p : Panel) :
    1 ≤ sSup (panelValues p) ∧ sSup (panelValues p) ≤ Real.sqrt (2*(p.n:ℝ)-1) := by
  have hne : (1 : ℝ) ∈ panelValues p := by
    let P : Polynomial ℝ := 1
    refine ⟨fun t => P.eval t, ?_, p.lo, ⟨le_rfl, p.lt.le⟩, ?_⟩
    · intro t _
      simp [P]
    · rw [p.fit_exact P (by simpa [P] using p.pos)]
      simp [P]
  have hb : ∀ z ∈ panelValues p, z ≤ p.factor := by
    rintro z ⟨f, hf, x, hx, rfl⟩
    have h := p.fit_bound (by norm_num : (0:ℝ) ≤ 1) (f ∘ p.point)
      (fun j => hf _ (p.point_mem j)) hx
    rw [mul_one] at h
    exact h
  exact ⟨le_csSup ⟨p.factor, fun _ h => hb _ h⟩ hne, csSup_le ⟨1, hne⟩ hb⟩

/-- Both claims of cert-chebyshev in supremum form, for any panel
    length and positive interpolation order. -/
theorem chebyshev_sup (p : Panel) :
    sSup (panelValues p) ≤ Real.sqrt (2*(p.n:ℝ)-1) ∧
    ∀ (f : ℝ → ℝ) (b A : ℝ), 0 < b → 0 ≤ A → DiscBound p.interval f b A →
      panelSup p f ≤ 2*A*(p.width/(4*b))^p.n := by
  refine ⟨(panel_operator p).2, ?_⟩
  intro f b A hb hA hf
  obtain ⟨⟨x, hx, he⟩, _⟩ := panel_error_max p f (hf.continuousOn hb)
  rw [← he]
  exact p.fit_error hb hA hf hx

end SHEUnified.R1
end
