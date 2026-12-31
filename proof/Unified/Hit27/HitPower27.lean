import Unified.Hit27.HitMarginal27
import Unified.Hit27.HitActual27

/- Interface to L30. Every terminal law here is obtained from the given
   ordinary driver on its own space. Arbitrary convergent starts are
   allowed, including atomic and zero initial measures. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HitLimit27
open G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1400000

open Unified.Local16.ClockRoot (Driver)
open Unified.Local16.Strong (Fixed)
open Unified.Hit27 (Realized)
open Unified.Laplace30 (PowerLimit Terminal mass mass_eq)
variable {a γ : ℝ} {μ : State}

def asRegular (B : Fixed a) : Regular a := ⟨B.scheme,by simp [Fixed.scheme]⟩

section
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : Driver P F a} {B : Fixed a} {Q : ℝ≥0 → Terminal}

theorem read_white (hq : Realized d B γ Q) (e : a = 2) (b : Regular 2)
    (hc : HEq B.scheme b.val) (μ : State) :
    ∃ r : Run.{u} WhiteData, White b γ μ r ∧ ∀ t, r.S.P.map (r.X t) = Q t μ := by
  obtain ⟨Y,z,h,hmap⟩ := hq μ
  cases d with
  | white W =>
    rw [eq_of_heq hc] at h
    change Series.WhitePath W b.val γ μ Y z at h
    let S : G23.JointLaw.Space.{u} := {Ω := Ω, P := P, ℱ := F}
    let r : Run.{u} WhiteData := ⟨S,Y,z,whiteRecord W,white_meas W⟩
    exact ⟨r,⟨⟨by norm_num,le_rfl,h.range.1,h.range.2⟩,W,⟨h.data,h.equation⟩,rfl⟩,hmap⟩
  | @marked δ J => exact (δ.property.2.ne e).elim

theorem read_marked (hq : Realized d B γ Q) (δ : Stable.Index) (e : a = δ.val)
    (b : Regular δ.val) (hc : HEq B.scheme b.val) (μ : State) :
    ∃ r : Run.{u} MarkedData, Marked δ b γ μ r ∧ ∀ t, r.S.P.map (r.X t) = Q t μ := by
  obtain ⟨Y,z,h,hmap⟩ := hq μ
  cases d with
  | white W => exact (δ.property.2.ne e.symm).elim
  | @marked δ' J =>
    have he : δ' = δ := Subtype.ext e
    subst δ'
    rw [eq_of_heq hc] at h
    change Series.MarkedPath J b.val γ μ Y z at h
    let S : G23.JointLaw.Space.{u} := {Ω := Ω, P := P, ℱ := F}
    let r : Run.{u} MarkedData := ⟨S,Y,z,fullArray J .all,fullArray_meas_filtered J .all⟩
    exact ⟨r,⟨⟨δ.property.1,δ.property.2.le,h.range.1,h.range.2⟩,J,
      ⟨h.data,h.equation⟩,rfl⟩,hmap⟩
end

def AtLimit (P : ℕ → Measure State) (μ : State) (a γ : ℝ) (t : ℝ≥0) : Prop :=
  ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (_ : G.IsRightContinuous) (_ : G.IsComplete Q)
      (X : Paths.Process Ω) (z : Paths.Field Ω) (K : ℝ≥0 → Kernel State State),
      Theory15.BoundaryPower Q G μ X z K a γ ∧ Measurable (X t) ∧
      ∀ g : ℝ →ᵇ ℝ, Tendsto
        (fun j => ∫ η, g (mass η) ∂P (ψ j)) atTop
        (𝓝 (∫ ω, g (mass (X t ω)) ∂Q))

theorem at_limit {D : Type} [MeasurableSpace D] {r : ℕ → Run.{u} D}
    {t : ℝ≥0} (ht : 0 < t) {P : ℕ → Measure State}
    (hm : ∀ n, Measurable ((r n).X t)) (he : ∀ n, (r n).S.P.map ((r n).X t) = P n)
    (h : HasPowerMass r μ a γ) : AtLimit.{u} P μ a γ t := by
  obtain ⟨ψ,q,X,K,hψ,hw,hX,hs⟩ := h
  refine ⟨ψ,hψ,q.S.Ω,q.S.m,q.S.P,q.S.prob,q.S.ℱ,q.S.rc,q.S.complete,X,q.u,K,hw,hX t,?_⟩
  intro g
  have hdist := hs t ht
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdist.tendsto g
  simp only [Measure.coe_toProbabilityMeasure] at hi
  rw [integral_map hdist.aemeasurable_limit g.continuous.measurable.aestronglyMeasurable] at hi
  have hg : Measurable (fun η : State => g (mass η)) :=
    (g.continuous.comp Laplace30.mass_cont).measurable
  simp only [mass_eq] at hg ⊢
  apply hi.congr'
  filter_upwards with n
  rw [← he,integral_map (hdist.forall_aemeasurable n) g.continuous.measurable.aestronglyMeasurable,
    integral_map (hm (ψ n)).aemeasurable hg.aestronglyMeasurable] <;> rfl

theorem power_limit {Ξ : ℕ → Type u} [m : ∀ n, MeasurableSpace (Ξ n)]
    {P : ∀ n, Measure (Ξ n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (m n)} [hF : ∀ n, (F n).IsComplete (P n)]
    [hR : ∀ n, (F n).IsRightContinuous]
    {D : ∀ n, Driver (P n) (F n) a} {B : ℕ → Fixed a} {Q : ℕ → ℝ≥0 → Terminal}
    (ha : 1 < a ∧ a ≤ 2) (hg : 1/a ≤ γ ∧ γ < 1)
    (hb : Exhausts B) (hq : ∀ n, Realized (D n) (B n) γ (Q n))
    {v : ℝ} (hv : 0 < v) : PowerLimit.{u} (fun n => Q n v.toNNReal) a γ v := by
  intro φ hφ ν μ h
  have ht := Real.toNNReal_pos.mpr hv
  have ha' : 0 < a := zero_lt_one.trans ha.1
  have hγ : 0 < γ := (one_div_pos.mpr ha').trans_le hg.1
  have hto := (toward_power hb hγ).subseq hφ
  change AtLimit.{u} (fun n => Q (φ n) v.toNNReal (ν n)) μ a γ v.toNNReal
  by_cases he : a = 2
  · subst a
    choose r hr hm using fun n => read_white (hq (φ n)) rfl (asRegular (B (φ n))) HEq.rfl (ν n)
    exact at_limit (r := r) ht (fun n => X_meas (white_input (hr n)) _)
      (fun n => hm n _) (white_limit h hr hto)
  · let δ : Stable.Index := ⟨a,ha.1,lt_of_le_of_ne ha.2 he⟩
    choose r hr hm using fun n =>
      read_marked (hq (φ n)) δ rfl (asRegular (B (φ n))) HEq.rfl (ν n)
    exact at_limit (r := r) ht (fun n => X_meas (marked_input (hr n)) _)
      (fun n => hm n _) (marked_limit h hr hto)

end HitLimit27
