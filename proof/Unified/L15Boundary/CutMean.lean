import Unified.L15Boundary.CutDetection

/-! Lower expectation after multiplication by the original history
weight. No independence between the label weights is used. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
open SHEUnified.PairFive.Repair
open SHEUnified.Group19.Killed (Right FixedPull simultaneous)
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b k c C c₂ C₂ p₀ : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    {N : ℝ≥0 → Ω → E} {sol : Family E} {μ : State}
    {L : Laws E} {ρ : Measure E} {f : Reader E}
    {α γ ξ R : ℝ} {reg : Fixed α}

theorem weighted_lower {G : MeasurableSpace Ω} {B V : ℝ}
    (le : G ≤ m) (hb : 0 < B) {w I : Ω → ℝ}
    (mw : Measurable[G] w) (bw : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ B)
    (ii : Integrable I P) (low : ∀ᵐ z ∂P, 0 < w z → V * B ≤ P[I | G] z) :
    Integrable w P ∧ Integrable (fun z => w z / B * I z) P ∧
    V * (∫ z, w z ∂P) ≤ ∫ z, w z / B * I z ∂P := by
  let u := fun z => w z / B
  have iw : Integrable w P :=
    (integrable_const B).mono' (mw.mono le le_rfl).aestronglyMeasurable
      (bw.mono fun _ h => (Real.norm_of_nonneg h.1).le.trans h.2)
  have mu : Measurable[G] u := mw.div_const _
  have bd : ∀ᵐ z ∂P, ‖u z‖ ≤ 1 := by
    filter_upwards [bw] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ u z from div_nonneg hz.1 hb.le)]
    exact (div_le_one hb).mpr hz.2
  have ib : Integrable (u * I) P :=
    ii.bdd_mul (mu.mono le le_rfl).aestronglyMeasurable bd
  have pull := condExp_mul_of_stronglyMeasurable_left mu.stronglyMeasurable ib ii
  refine ⟨iw,ib,?_⟩
  change _ ≤ ∫ z, (u * I) z ∂P
  rw [← integral_const_mul,← integral_condExp le (f := u * I)]
  refine integral_mono_ae (iw.const_mul V) integrable_condExp ?_
  filter_upwards [pull,bw,low] with z eq h est
  rw [eq,Pi.mul_apply]
  rcases h.1.eq_or_lt with zero|pos
  · simp [u,← zero]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (est pos)
      (show 0 ≤ u z from div_nonneg h.1 hb.le))
    exact le_of_eq (by unfold u; field_simp)

variable {U V : ℝ}

theorem CutResult.first_moment (r : CutResult p n X θ c C U V) (hh : 0 < h) :
    Integrable p.w P ∧ Integrable (fun z => p.w z / h^a * p.hit c C z) P ∧
    V * (∫ z, p.w z ∂P) ≤ ∫ z, p.w z / h^a * p.hit c C z ∂P :=
  weighted_lower (F.le _) (Real.rpow_pos_of_pos hh a) p.wm p.wb
    (show Integrable (p.hit c C) P from
      (integrable_const (μ := P) (1:ℝ)).indicator r.first) r.early

universe w
variable {β D : ℝ} {hq : 2 < q} {hk : 0 < K}

theorem ReadCuts.first_moment {z : Stage.{u,w} q H a β K A D hq hk}
    {Y : Paths.Process z.Ω} {T : labels z.h → z.Ω → z.Ω}
    (cuts : ReadCuts z Y T c C U V) :
    letI := z.m
    letI := z.pr
    letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
    let W := fun i => (z.d true i).w
    let Z := fun i x => W i x / z.h^a * (z.d true i).hit c C x
    Integrable (fun x => ∑ i, W i x) z.P ∧ Integrable (fun x => ∑ i, Z i x) z.P ∧
    V * (∫ x, ∑ i, W i x ∂z.P) ≤ ∫ x, ∑ i, Z i x ∂z.P := by
  letI := z.m
  letI := z.pr
  letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
  let W := fun i => (z.d true i).w
  let Z := fun i x => W i x / z.h^a * (z.d true i).hit c C x
  have bound := fun i => (cuts i).first_moment z.hh
  have iw : ∀ i, Integrable (W i) z.P := fun i => (bound i).1
  have iz : ∀ i, Integrable (Z i) z.P := fun i => (bound i).2.1
  refine ⟨integrable_finsetSum _ (f := W) (fun i _ => iw i),
    integrable_finsetSum _ (f := Z) (fun i _ => iz i),?_⟩
  change V * (∫ x, ∑ i, W i x ∂z.P) ≤ ∫ x, ∑ i, Z i x ∂z.P
  rw [integral_finsetSum _ (f := W) (fun i _ => iw i),
    integral_finsetSum _ (f := Z) (fun i _ => iz i),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (bound i).2.2

end SHEUnified.PairFive.Restart
