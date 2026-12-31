import DF5R9Physical

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5.Original
open Unified.Local17 Unified.JointTransport
open SHEUnified.Group12 (PaperWitness)
open SHEClosed.Actual.Regularity
set_option maxRecDepth 2000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
universe w z
variable {K : Physical.Law} {α γ ρ k h s x ε C : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}
    {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ ν : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

/-- The unshifted physical cut of the question. -/
def cut (s h : ℝ) : ℝ≥0 := (s-400*h).toNNReal

def χ (x : ℝ) := Real.exp (-Real.sqrt (1+x^2))

def ξ (X : Paths.Process Ω) (k h s x : ℝ) (ω : Ω) : FiniteMeasure ℝ :=
  zoomState (X (cut s h) ω) h k x

def ζ (X Y : Paths.Process Ω) (k h s x : ℝ) (ω : Ω) : SignedMeasure ℝ :=
  h ^ (-k-1/2) • ((X s.toNNReal ω : Measure ℝ).toSignedMeasure -
    (Y s.toNNReal ω : Measure ℝ).toSignedMeasure).map (fun y => (y-x)/Real.sqrt h)

def U (u : Paths.Field Ω) (k h s x : ℝ) (ω : Ω) (r y : ℝ) :=
  h^(-k) * (u (s+h*r).toNNReal ω (x+Real.sqrt h*y) : ℝ)

def Eh (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (u v : Paths.Field Ω) (k h s x : ℝ) (ω : Ω) :=
  P[fun a => ∫ r in Icc (0:ℝ) 1, ∫ y in Icc (-1/2:ℝ) (1/2),
    χ (x+Real.sqrt h*y) / χ x *
      (|U u k h s x a r y - U v k h s x a r y| -
        ∫ q, heatKernel r (y-q) ∂(ζ X Y k h s x a).totalVariation) | F (cut s h)] ω

def factor (μ : FiniteMeasure ℝ) :=
  (∫ y, heatKernel (256*402) y ∂μ.toMeasure) ^ (1/4 : ℝ) *
    (1 + ∫ y, heatKernel 1 y ∂μ.toMeasure) ^ (-8 : ℝ)

/-- Zoom about x for terminal time s + 2h and remaining time d. -/
def terminalZoom (X : Paths.Process Ω) (k s h x d : ℝ) (ω : Ω) :=
  zoomState (X (s+2*h-d).toNNReal ω) d k x

def Dh (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (k ρ h s x : ℝ) (ω : Ω) :=
  Real.sqrt (Φ (terminalZoom X k s h x (402*h) ω) * Φ (terminalZoom Y k s h x (402*h) ω)) -
    (402:ℝ)^ρ * P[fun a =>
      Real.sqrt (Φ (terminalZoom X k s h x h a) * Φ (terminalZoom Y k s h x h a)) | F (cut s h)] ω

theorem initial_zoom (X : Paths.Process Ω) (k s h x : ℝ) (ω : Ω) :
    terminalZoom X k s h x (402*h) ω = zoomState (X (cut s h) ω) (402*h) k x := by
  unfold terminalZoom cut
  rw [show s+2*h-402*h = s-400*h by ring]

theorem final_zoom (X : Paths.Process Ω) (k s h x : ℝ) (ω : Ω) :
    terminalZoom X k s h x h ω = zoomState (X (s+h).toNNReal ω) h k x := by
  unfold terminalZoom
  rw [show s+2*h-h = s+h by ring]

theorem signed_error (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (u v : Paths.Field Ω) (k h s x : ℝ) (ω : Ω) :
    Eh P F X Y u v k h s x ω =
      P[rawError X Y u v s h k x | F (s-400*h).toNNReal] ω := rfl

theorem deficit (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (k ρ h s x : ℝ) (ω : Ω) :
    Dh P F Φ X Y k ρ h s x ω = zoomLoss P F Φ X Y k ρ h (s+2*h) x ω := by
  unfold zoomLoss
  rw [show s+2*h-402*h = s-400*h by ring] <;> rfl

def Sections (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k ρ ε C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℝ, 400*h < s → ∀ x : ℝ, ∀ᵐ ω ∂P,
    0 ≤ Dh P F Φ X Y k ρ h s x ω ∧
    max (Eh P F X Y u v k h s x ω) 0 ≤
      ε * (factor (ξ X k h s x ω) + factor (ξ Y k h s x ω)) +
        C * Dh P F Φ X Y k ρ h s x ω

theorem sections (a : ErrorSectionBound P F Φ X Y u v k ρ ε C) :
    Sections P F Φ X Y u v k ρ ε C := by
  intro h hh hu s hs x
  filter_upwards [a h hh hu s hs x] with ω hw
  rw [deficit,signed_error]
  exact hw

theorem local_error_white (hg : 1/2 ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} 2 γ K ρ Φ G) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (W : WhiteNoise P F), Gaussian.Solution W γ μ X u → Gaussian.Solution W γ ν Y v →
      Sections P F Φ X Y u v (SHEClosed.Joint.scaling 2 γ) ρ ε C := by
  obtain ⟨B,hB,est⟩ := white_local_sections.{w,z} hg q he
  refine ⟨B,hB,?_⟩
  intro S mS Q ip L r c μ ν X Y u v W hx hy
  exact sections (est W hx hy)

theorem local_error_jump (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (D : Stable.MarkedPRM a P F), Stable.LocalSolution D γ μ X u →
      Stable.LocalSolution D γ ν Y v →
      Sections P F Φ X Y u v (SHEClosed.Joint.scaling a.val γ) ρ ε C := by
  obtain ⟨B,hB,est⟩ := jump_local_sections.{w,z} a hg q he
  refine ⟨B,hB,?_⟩
  intro S mS Q ip L r c μ ν X Y u v D hx hy
  exact sections (est D hx hy)

end CriticalGeometry.DF5.Original
end
