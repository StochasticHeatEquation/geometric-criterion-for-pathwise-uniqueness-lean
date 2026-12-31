import Unified.VisitPair.Sampling
import Unified.VisitPair.Requests

/- An optional application interface.  No rescaled stochastic equation is
postulated by biased_first_sampling_visit.  To obtain its ordinary premise
from the diagonal, this module isolates the simultaneous change of driver
and coefficient that still has to be instantiated. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16 Local18.Focus G23.Sampling

universe w j

def scaledPath {Ω : Type w} (u k x : ℝ) (X : Paths.Process Ω) : Paths.Process Ω :=
  fun t ω => focus u k x (X (u.toNNReal*t) ω)

variable {α γ h u k H C₂ C c e : ℝ}
section
variable {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}

/-- The rescaling input says only that the two transformed processes solve
the original equations for the transformed parameters on a shared input.
No estimate, error rate or observation enters the conclusion. -/
def ScaledDynamics (d : ClockRoot.Driver P F α) (b : Strong.Fixed α)
    (γ u k H C₂ : ℝ) : Prop :=
  ∀ x ∈ centers, ∀ μ ν : State, heat (2*H+4) 0 (focus u k x μ) ≤ C₂ →
    supported (focus u k x ν) → total (focus u k x ν) ≤ 1 → 0 < total (focus u k x ν) →
    ∀ (X Y : Paths.Process Ω) (v v' : Paths.Field Ω),
      SchemePath d b.scheme γ (μ+ν) X v → SchemePath d b.scheme γ μ Y v' →
      ∃ (G : Filtration ℝ≥0 ms) (_ : G.IsComplete P) (_ : G.IsRightContinuous)
        (D : ClockRoot.Driver P G α) (l : Strong.Fixed α) (V V' : Paths.Field Ω),
        l.ξ = b.ξ/u^k ∧ l.A = zoom u x b.A ∧
        SchemePath D l.scheme γ (focus u k x μ + focus u k x ν) (scaledPath u k x X) V ∧
        SchemePath D l.scheme γ (focus u k x μ) (scaledPath u k x Y) V'

theorem ordinary_zero {μ ν : State} {X Y : Paths.Process Ω} {v v' : Paths.Field Ω}
    (hx : SchemePath d b.scheme γ (μ+ν) X v) (hy : SchemePath d b.scheme γ μ Y v')
    {x : ℝ} (hu : 0 < u) (hn : total (focus u k x ν) = 0) (he : 0 ≤ e) (H C c : ℝ) :
    c*total (focus u k x ν) - e ≤ ∫ ω,
      income unit (heat H 0) C c 1 (focus u k x (X u.toNNReal ω))
        (focus u k x (Y u.toNNReal ω)) ∂P := by
  have hz := hn
  rw [focus_total hu] at hz
  have h := identical_zero (b:=b) hx hy ((div_eq_zero_iff.mp hz).resolve_right
    (weight_pos hu k).ne')
  rw [hn,mul_zero,zero_sub]
  refine (neg_nonpos.mpr he).trans_eq ?_
  symm
  refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
  filter_upwards [h] with ω ho
  simp [ho,income,diff]

theorem ordinary_from_profile {win : FirstWindow.{w} α γ H C₂ c C}
    {hu : 0 < u}
    (bound : RequestBound (FirstWindow.requestOne.{w,j} win k u 2 1 hu
      (by norm_num) zero_lt_one) b.ξ b.A e)
    (he : 0 ≤ e) (scale : ScaledDynamics d b γ u k H C₂) :
    OrdinaryInUnits d b γ u k H C₂ C c e := by
  intro x hx μ ν hm hs hz X Y v v' hX hY
  have nn : 0 ≤ total (focus u k x ν) := measureReal_nonneg
  rcases nn.eq_or_lt with hn|hn
  · exact ordinary_zero (b:=b) hX hY hu hn.symm he H C c
  obtain ⟨G,hG,hR,D,l,V,V',hξ,hA,Xs,Ys⟩ := scale x hx μ ν hm hs hz hn X Y v v' hX hY
  let t : Trial.{w} α γ :=
    { Ω := Ω, P := P, F := G, d := D, b := l, μ := focus u k x μ, ν := focus u k x ν,
      supp := hs, size := hz, X := scaledPath u k x X, Y := scaledPath u k x Y,
      v := V, v' := V', x := Xs, y := Ys }
  have hb := sub_le_comm.mp (request_bound bound (abs_le.mpr hx) t hξ hA hm)
  have p := pair_of_paths (b:=l) Xs Ys
  have mf : MeasurableSet (firstEvent (scaledPath u k x X) (scaledPath u k x Y) H C c) :=
    (measurableSet_le ((meas_heat H 0).comp ((p.ay 1).mono (G.le _) le_rfl))
      measurable_const).inter (measurableSet_le measurable_const
        ((meas_mass unit_meas).comp ((p.ax 1).mono (G.le _) le_rfl)))
  refine hb.trans_eq ?_
  change firstObs P (scaledPath u k x X) (scaledPath u k x Y) H C c = _
  rw [firstObs, ← integral_indicator mf]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [firstEvent,Set.indicator,mem_ofPred_eq,Z,scaledPath,mul_one,income]

end

section
variable {Ω : ℕ → Type w} [ms : ∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (ms n)} [∀ n, (F n).IsComplete (P n)]
    [∀ n, (F n).IsRightContinuous]
    {d : ∀ n, ClockRoot.Driver (P n) (F n) α} {b : ℕ → Strong.Fixed α}

theorem sampling_request {win : FirstWindow.{w} α γ H C₂ c C}
    {hu : 0 < u} {m err : ℕ → ℝ}
    (maj : Majorant (FirstWindow.requestOne.{w,j} win k u 2 1 hu
      (by norm_num) zero_lt_one) (fun n => (b n).ξ) (fun n => (b n).A) m err)
    (scale : ∀ᶠ n in atTop, ScaledDynamics (d n) (b n) γ u k H C₂) :
    (∀ n, 0 ≤ err n) ∧ Tendsto (fun n => err n / m n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, OrdinaryInUnits (d n) (b n) γ u k H C₂ C c (err n) := by
  refine ⟨maj.1,maj.2.1,?_⟩
  filter_upwards [maj.2.2,scale] with n hn hs
  exact ordinary_from_profile (win:=win) (hu:=hu) hn (maj.1 n) hs

end
end Unified.VisitPair
