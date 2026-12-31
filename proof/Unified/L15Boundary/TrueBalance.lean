import Unified.L15Boundary.StopTail
import Unified.L15Boundary.Tube

/-! No bound at an arbitrary random time is assumed. Trial.bound and
Trial.dom are used separately at each deterministic observation only. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing Group06.Disjoint
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SHEUnified.PairFive.Separate
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ} {J : ℕ}
    {p : Trial P F q H a K A h} {δ : Ω → State}
    {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}


theorem trial_upper (p : Trial P F q H a K A h) {v : ℝ≥0} (hv : v ∈ Icc p.t 2) :
    Martingale (fun t : Icc p.t v => p.M t.val) (interval F p.t v) P := by
  let lift (t : Icc p.t v) : Icc p.t (2:ℝ≥0) :=
    ⟨t.val,t.property.1,t.property.2.trans hv.2⟩
  exact ⟨fun t => p.mart.stronglyAdapted (lift t),
    fun {i j} hij => p.mart.condExp_ae_eq (show lift i ≤ lift j from hij)⟩

theorem trial_integrable (p : Trial P F q H a K A h) {v t : ℝ≥0}
    (hv : v ∈ Icc p.t 2) (ht : t ∈ Icc p.t v) : Integrable (p.X v t) P := by
  have inside : t ∈ Icc p.t (2:ℝ≥0) := ⟨ht.1,ht.2.trans hv.2⟩
  have upper : Integrable (p.M t) P := p.mart.integrable ⟨t,inside⟩
  refine upper.mono' ((p.xm v hv t ht).mono (F.le _) le_rfl).aestronglyMeasurable ?_
  filter_upwards [p.xn v hv,p.bound v hv t ht,p.dom t inside] with x nn lo hi
  rw [Real.norm_of_nonneg (nn t ht)]
  exact lo.trans hi

theorem stopped_balance (p : Trial P F q H a K A h) {v : ℝ≥0}
    (hv : v ∈ Icc p.t 2) {B : Set Ω} (mb : MeasurableSet[F p.t] B) :
    (∫ x in B, p.X v p.t x ∂P) = ∫ x in B, p.mass v x ∂P := by
  have first : p.t ∈ Icc p.t v := ⟨le_rfl,hv.1⟩
  have last : v ∈ Icc p.t v := ⟨hv.1,le_rfl⟩
  have endint := trial_integrable p hv last
  have eq : (∫ x in B, p.X v v x ∂P) = ∫ x in B, p.mass v x ∂P :=
    integral_congr_ae (ae_restrict_of_ae (p.endpoint v hv))
  rw [← eq]
  apply le_antisymm
  · refine Stops.local_cut_le hv.1 mb (p.loc v hv) (trial_upper p hv) ?_ endint
    intro t ht
    exact (p.bound v hv t ht).trans (p.dom t ⟨ht.1,ht.2.trans hv.2⟩)
  · have loc := FarPair.condLocal le_rfl hv.1 (p.xm v hv p.t first) (p.loc v hv) (p.xn v hv)
    have nn : 0 ≤ᵐ[P] p.X v v := (p.xn v hv).mono fun _ h => h v last
    have cap : P[p.X v v | F p.t] ≤ᵐ[P] p.X v p.t := by
      filter_upwards [loc,condLExp_ofReal (F p.t) endint nn,p.xn v hv]
        with x hloc hreal pos
      rw [hreal] at hloc
      exact (ENNReal.ofReal_le_ofReal_iff (pos p.t first)).mp hloc
    rw [← setIntegral_condExp (F.le p.t) endint mb]
    exact setIntegral_mono_ae integrable_condExp.integrableOn
      (trial_integrable p hv first).integrableOn cap

theorem trial_balance (p : Trial P F q H a K A h) : Balance p :=
  stopped_balance p ⟨p.time,le_rfl⟩ p.mc

theorem actual_initial_mean (tube : CanonicalTube p J) (mesh : h = s J) (small : h ≤ 1/8)
    (sch : FarPair.Schedule Ξ Q W p.t p.x p.J)
    (value : ∀ᵐ w ∂P.restrict p.cut,
      p.X 2 p.t w = ∫ y, FarPair.survival Q W p.J p.t 2 y ∂(δ w).toMeasure) :
    DS5.Cut.InitialMean p δ W Q J :=
  (initialMean_iff_balance tube mesh small sch value).mpr (trial_balance p)

theorem mean_from_start (tube : CanonicalTube p J) (mesh : h = s J) (small : h ≤ 1/8)
    (sch : FarPair.Schedule Ξ Q W p.t p.x p.J)
    (ν : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (start : ∀ᵐ w ∂P.restrict p.cut, ν p.t w = δ w)
    (pair : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, ∀ᵐ w ∂P,
      p.X v r w = ∫ y, FarPair.survival Q W p.J r v y ∂(ν r w).toMeasure) :
    DS5.Cut.InitialMean p δ W Q J := by
  apply actual_initial_mean tube mesh small sch
  filter_upwards [start,ae_restrict_of_ae
    (pair 2 ⟨p.time,le_rfl⟩ p.t ⟨le_rfl,p.time⟩)] with x hx obs
  rw [obs,hx]

end SHEUnified.PairFive.Separate
