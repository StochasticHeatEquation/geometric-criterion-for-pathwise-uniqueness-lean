import Unified.DotTakeover.TerminalInterval.Decay
import Unified.DotTakeover.TerminalInterval.Future
import Unified.Local16.MassBias
import Mathlib.MeasureTheory.Measure.Sub

/-! The exact g = 1 interface of laplace-order-proof. It acts on an
ordinary pair with deterministic starts, with no change of measure, no
random cut and no interval estimate in its input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

def OrderOne (α γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {σ₀ ν : State} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
    SchemePath d b.scheme γ (σ₀+ν) X u → SchemePath d b.scheme γ σ₀ Y v →
    (∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure) →
    ∀ h : ℝ≥0, 0 < h → ∀ Ψ : State → ℝ, Measurable Ψ →
      (∀ η, 0 ≤ Ψ η) → (∃ B, ∀ η, Ψ η ≤ B) →
      (∀ x y : State, y.toMeasure ≤ x.toMeasure → Ψ x ≤ Ψ y) →
      (∫ w, massDifference X Y w h * Ψ (Y h w) ∂P) ≤
        (ν.mass:ℝ) * ∫ w, Ψ (Y h w) ∂P

theorem mass_increment (μ ν : State) : ((μ+ν).mass : ℝ) - μ.mass = ν.mass := by
  have e : (μ+ν).mass = μ.mass + ν.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, ENNReal.coe_add, FiniteMeasure.ennreal_mass,
      FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_add, add_apply]
  rw [e, NNReal.coe_add, add_sub_cancel_left]

theorem lower_le (μ ν : State) : μ.toMeasure ≤ (μ+ν).toMeasure := by
  rw [FiniteMeasure.toMeasure_add]
  intro A
  rw [add_apply]
  exact le_self_add

theorem mass_meas : Measurable (fun η : State => (η.mass : ℝ)) :=
  ((Measure.measurable_coe (α:=ℝ) MeasurableSet.univ).comp measurable_subtypeVal).ennreal_toReal

/-- Projection of the second inequality of laplace-order-proof onto
the original regularized pair. The first inequality on the Laplace
functional is not used here. -/
def LaplaceOrderCorr (α γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {σ₀ ν : State} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
    SchemePath d b.scheme γ (σ₀+ν) X u → SchemePath d b.scheme γ σ₀ Y v →
    (∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure) →
    ∀ h : ℝ≥0, 0 < h →
    ∀ g : ℝ → ℝ, Measurable g → (∀ z, 0 ≤ g z) → (∃ B, ∀ z, g z ≤ B) →
    ∀ Ψ : State → ℝ, Measurable Ψ → (∀ η, 0 ≤ Ψ η) → (∃ B, ∀ η, Ψ η ≤ B) →
      (∀ x y : State, y.toMeasure ≤ x.toMeasure → Ψ x ≤ Ψ y) →
      (∫ w, (∫ z, g z ∂((X h w).toMeasure - (Y h w).toMeasure)) * Ψ (Y h w) ∂P) ≤
        (∫ z, (∫ a, SheTheorem.heatKernel h (z-a) * g a) ∂ν.toMeasure) *
          ∫ w, Ψ (Y h w) ∂P

private theorem one_mass (η : State) : (∫ _z : ℝ, (1:ℝ) ∂η.toMeasure) = (η.mass:ℝ) := by
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def,← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal]

private theorem one_gap (μ ν : State) (ho : ν.toMeasure ≤ μ.toMeasure) :
    (∫ _z : ℝ, (1:ℝ) ∂(μ.toMeasure - ν.toMeasure)) = (μ.mass:ℝ) - ν.mass := by
  let δ : State := ⟨μ.toMeasure - ν.toMeasure, inferInstance⟩
  have e : ν + δ = μ := by
    rw [add_comm]
    exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le ho)
  have hm := mass_increment ν δ
  rw [e] at hm
  exact (one_mass δ).trans hm.symm

theorem orderOne_of_corr {α γ : ℝ} (corr : LaplaceOrderCorr.{v} α γ) :
    OrderOne.{v} α γ := by
  intro Ω m P hP F hF hR d b σ₀ ν X Y u v x z ho h hh Ψ mΨ nΨ bΨ dΨ
  have H := corr (d:=d) (b:=b) (σ₀:=σ₀) (ν:=ν) (u:=u) (v:=v) x z ho h hh
    (fun _ => 1) measurable_const (fun _ => zero_le_one) ⟨1,fun _ => le_rfl⟩ Ψ mΨ nΨ bΨ dΨ
  have H1 : (∫ z, (∫ a, SheTheorem.heatKernel h (z-a) * (1:ℝ)) ∂ν.toMeasure) =
      (ν.mass:ℝ) := by
    simp_rw [mul_one,SheTheorem.integral_heatKernel_sub (NNReal.coe_pos.mpr hh)]
    exact one_mass ν
  rw [H1] at H
  refine le_trans (le_of_eq (integral_congr_ae ?_)) H
  filter_upwards [ho] with w hw
  rw [one_gap _ _ (hw h)]
  rfl

section Paths
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ p C : ℝ} {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem gap_martingale (x : SchemePath d b.scheme γ μ X u)
    (z : SchemePath d b.scheme γ ν Y v) :
    Martingale (fun t w => massDifference X Y w t) F P := by
  have hx := (regularized_bounds (L:=d) (c:=b.scheme) (μ:=μ) (u:=u)
    x (le_refl μ.mass)).1.heat.martingale
  have hz := (regularized_bounds (L:=d) (c:=b.scheme) (μ:=ν) (u:=v)
    z (le_refl ν.mass)).1.heat.martingale
  exact hx.sub hz

theorem ordered_estimate (order : OrderOne.{v} α γ) (lap : Laplace.{v} α γ p C)
    (x : SchemePath d b.scheme γ μ X u) (z : SchemePath d b.scheme γ ν Y v)
    (hle : ν.toMeasure ≤ μ.toMeasure) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) :
    (∫ w, massDifference X Y w h * pay (powerIndex α γ) h y (Y h w) ∂P) ≤
      ((μ.mass:ℝ) - ν.mass) * bound C p (powerIndex α γ) h y ν := by
  let δ : State := ⟨μ.toMeasure - ν.toMeasure, inferInstance⟩
  have e : ν + δ = μ := by
    rw [add_comm]
    exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le hle)
  have x' : SchemePath d b.scheme γ (ν+δ) X u := by rw [e]; exact x
  have ho := Strong.pathwise_order (d:=d) (b:=b) z x hle
  let k := powerIndex α γ
  have h1 := order (d:=d) (b:=b) (σ₀:=ν) (ν:=δ) (u:=u) (v:=v) x' z ho h hh
    (pay k h y) (pay_meas k h y) (fun _ => (Real.exp_pos _).le)
    ⟨1,pay_le k h y⟩ (pay_down k h y)
  have eq := mass_increment ν δ
  rw [e] at eq
  rw [eq]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (lap (d:=d) (b:=b.scheme) (μ:=ν) (u:=v) z h hh y) (NNReal.coe_nonneg _))

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Strong.Reader E} {R N : Ω → E} {s h : ℝ≥0}

def cost (f : Strong.Reader E) (k : ℝ) (h : ℝ≥0) (y : ℝ)
    (q : (State × State) × E) : ℝ :=
  ((((f (q.1.1,q.2)).val h).mass : ℝ) - ((f (q.1.2,q.2)).val h).mass) *
    pay k h y ((f (q.1.2,q.2)).val h)

theorem cost_meas (mf : Measurable f) (k : ℝ) (h : ℝ≥0) (y : ℝ) :
    Measurable (cost f k h y) := by
  have m1 : Measurable (fun q : (State × State) × E => (f (q.1.1,q.2)).val h) :=
    (measurable_pi_apply h).comp (measurable_subtypeVal.comp
      (mf.comp (measurable_fst.fst.prodMk measurable_snd)))
  have m2 : Measurable (fun q : (State × State) × E => (f (q.1.2,q.2)).val h) :=
    (measurable_pi_apply h).comp (measurable_subtypeVal.comp
      (mf.comp (measurable_fst.snd.prodMk measurable_snd)))
  have mp := (pay_meas k h y).comp m2
  exact ((mass_meas.comp m1).sub (mass_meas.comp m2)).mul mp

omit [IsProbabilityMeasure ρ] in
theorem reader_bound (order : OrderOne.{v} α γ) (lap : Laplace.{v} α γ p C)
    (r : Readers d b γ s ρ f R N) (hle : ν.toMeasure ≤ μ.toMeasure)
    (hh : 0 < h) (y : ℝ) :
    (∫ a, cost f (powerIndex α γ) h y ((μ,ν),a) ∂ρ) ≤
      ((μ.mass:ℝ) - ν.mass) * bound C p (powerIndex α γ) h y ν := by
  obtain ⟨u,x⟩ := r.actual μ
  obtain ⟨v,z⟩ := r.actual ν
  have mcf : Measurable (fun a => cost f (powerIndex α γ) h y ((μ,ν),a)) :=
    (cost_meas r.measurable _ _ _).comp (measurable_const.prodMk measurable_id)
  rw [← r.base.map_eq, integral_map r.base.measurable.aemeasurable mcf.aestronglyMeasurable]
  exact ordered_estimate (d:=d) (b:=b) order lap x z hle hh y

theorem cond_gap (order : OrderOne.{v} α γ) (lap : Laplace.{v} α γ p C)
    (r : Readers d b γ s ρ f R N) (x : SchemePath d b.scheme γ μ X u)
    (z : SchemePath d b.scheme γ ν Y v) (hle : ν.toMeasure ≤ μ.toMeasure)
    (hh : 0 < h) (y : ℝ) :
    P[fun w => massDifference X Y w (s+h) * pay (powerIndex α γ) h y (Y (s+h) w) | F s]
      ≤ᵐ[P] fun w => massDifference X Y w s * bound C p (powerIndex α γ) h y (Y s w) := by
  let k := powerIndex α γ
  let Z := fun w => (X s w,Y s w)
  have ax := (weak_data (d:=d) (b:=b.scheme) x).adapted
  have az := (weak_data (d:=d) (b:=b.scheme) z).adapted
  have mz : Measurable[F s] Z := (ax s).prodMk (az s)
  have mc := cost_meas r.measurable k h y
  have he : (fun w => massDifference X Y w (s+h) * pay k h y (Y (s+h) w)) =ᵐ[P]
      fun w => cost f k h y (Z w,N w) := by
    filter_upwards [r.restart x,r.restart z] with w h1 h2
    simp only [cost,Z,massDifference,h1 h,h2 h]
  have mp := (pay_meas k h y).comp ((az (s+h)).mono (F.le _) le_rfl)
  have mi : Integrable (fun w => massDifference X Y w (s+h) * pay k h y (Y (s+h) w)) P :=
    ((gap_martingale (d:=d) (b:=b) x z).integrable (s+h)).mul_bdd
      mp.aestronglyMeasurable (ae_of_all _ fun w => pay_norm k h y (Y (s+h) w))
  have hcond := (condExp_congr_ae (m:=F s) he).trans
    (after_integral (F.le s) mz r.future r.past mc (mi.congr he))
  have ho := Strong.pathwise_order (d:=d) (b:=b) z x hle
  filter_upwards [hcond,ho] with w hw hw'
  exact hw.trans_le (reader_bound order lap r (hw' s) hh y)

end Paths
end Unified.TerminalInterval
