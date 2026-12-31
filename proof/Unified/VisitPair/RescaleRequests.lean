import Unified.VisitPair.RescalePair

/- Connect the ordinary G23 requests to original physical paths at a fixed
grid. The common driver is retained throughout the proof. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16 Local18.Focus
open Local17.Physical (powerIndex)

universe w j
variable {α γ u k x H C₂ C c h e R U B : ℝ}

section
variable {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {v v' : Paths.Field Ω}

theorem first_actual_request {win : FirstWindow.{w} α γ H C₂ c C}
    {hu : 0 < u} (hk : k = powerIndex α γ)
    (bound : RequestBound (FirstWindow.requestOne.{w,j} win k u 2 1 hu
      (by norm_num) zero_lt_one) b.ξ b.A e)
    (he : 0 ≤ e) : OrdinaryInUnits d b γ u k H C₂ C c e := by
  subst k
  exact ordinary_from_profile (win:=win) (hu:=hu) bound he
    (scaled_dynamics d b γ H C₂ hu)

/-- The second request uses the same coefficient zoom as the first one.
Only ordinary-law expectation is taken here. The slot contains a time in
[1,2] and height in (0,1], both measured in unit coordinates. -/
theorem second_actual_request {win : SecondWindow.{w} α γ H C R B U}
    {slot : Slot} {hu : 0 < u} (hk : k = powerIndex α γ)
    (bound : RequestBound (SecondWindow.requestTwo.{w,j} win slot k u 2 1 hu
      (by norm_num) zero_lt_one) b.ξ b.A e)
    (hx : |x| ≤ 2) (p : SchemePath d b.scheme γ (μ+ν) X v)
    (q : SchemePath d b.scheme γ μ Y v')
    (hm : heat H 0 (focus u k x μ) ≤ C)
    (hs : supported (focus u k x ν)) (hz : total (focus u k x ν) ≤ 1) :
    B*slot.2.val*total (focus u k x ν) - e ≤
      secondObs P (scaledPath u k x X) (scaledPath u k x Y) slot.1.val R U slot.2.val := by
  subst k
  let k := powerIndex α γ
  let hT := Real.toNNReal_pos.mpr hu
  obtain ⟨hξ,hA,hX,hY⟩ := Dilation.pair (d:=d) (b:=b) hu x p q
  let t : Trial.{w} α γ :=
    { Ω := Ω, P := P, F := Local17.Zoom.changed F hT, d := Dilation.driver d hT x,
      b := Dilation.params b hT k x, μ := focus u k x μ, ν := focus u k x ν,
      supp := hs, size := hz, X := scaledPath u k x X, Y := scaledPath u k x Y,
      v := Local17.Zoom.field u.toNNReal k x v, v' := Local17.Zoom.field u.toNNReal k x v',
      x := hX, y := hY }
  exact second_request_use (h:=win) (hu:=hu) (v:=slot) bound hx t hξ hA hm

end

section
variable {Ω : ℕ → Type w} [ms : ∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (ms n)} [∀ n, (F n).IsComplete (P n)]
    [∀ n, (F n).IsRightContinuous]
    {d : ∀ n, ClockRoot.Driver (P n) (F n) α} {b : ℕ → Strong.Fixed α}
    {X Y : ∀ n, Paths.Process (Ω n)} {v v' : ∀ n, Paths.Field (Ω n)}
    {μ ν : ℕ → State} {err : ℕ → ℝ}

theorem sampling_request_actual {win : FirstWindow.{w} α γ H C₂ c C}
    {hu : 0 < u} {m : ℕ → ℝ} (hk : k = powerIndex α γ)
    (maj : Majorant (FirstWindow.requestOne.{w,j} win k u 2 1 hu
      (by norm_num) zero_lt_one) (fun n => (b n).ξ) (fun n => (b n).A) m err) :
    (∀ n, 0 ≤ err n) ∧ Tendsto (fun n => err n / m n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, OrdinaryInUnits (d n) (b n) γ u k H C₂ C c (err n) := by
  subst k
  exact sampling_request (d:=d) (b:=b) (win:=win) (hu:=hu) maj
    (Eventually.of_forall fun n => scaled_dynamics (d n) (b n) γ H C₂ hu)

/-- First sampling observation obtained from a normalized G23 request,
without a rescaling hypothesis, reader selection, or auxiliary cut. -/
theorem biased_from_majorant {win : FirstWindow.{w} α γ H C₂ c C}
    (hx : ∀ n, SchemePath (d n) (b n).scheme γ (μ n+ν n) (X n) (v n))
    (hy : ∀ n, SchemePath (d n) (b n).scheme γ (μ n) (Y n) (v' n))
    (hz : ∀ n, 0 < total (ν n)) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1)
    (hk : k = powerIndex α γ) (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (maj : Majorant (FirstWindow.requestOne.{w,j} win k u 2 1 hu (by norm_num) zero_lt_one)
      (fun n => (b n).ξ) (fun n => (b n).A) (fun n => total (ν n)) err)
    (tail : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (Q (P n) (X n) (Y n) (total (ν n))).real (exceed (X n) (Y n) δ)) atTop (𝓝 0)) :
    0 < c/2 ∧ 0 < c ∧ 0 < C ∧
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        c * bracket (fromGrid (P n) (X n) (Y n) (total (ν n)) h u k H C₂) - r n ≤
          bracket (toGrid (P n) (X n) (Y n) (total (ν n)) h u k H C c) := by
  obtain ⟨he,hr,ho⟩ := sampling_request_actual (d:=d) (b:=b)
    (hu:=hu) (win:=win) hk maj
  exact biased_first_sampling_visit (d:=d) (b:=b) hx hy hz hu uh hh hH hc hC he hr ho tail

end
end Unified.VisitPair
