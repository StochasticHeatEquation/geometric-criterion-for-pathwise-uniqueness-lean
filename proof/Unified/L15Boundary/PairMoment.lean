import Unified.L15Boundary.PairSplit
import Mathlib.Data.Finset.Max

/-! Reduction of the full small-scale grid estimate to exactly the ordered
far-pair estimate. All remaining probabilistic assumptions here are endpoint
consequences of the original success and martingale conditions. -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive

variable {ι : Type*} [Fintype ι] {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C B R A p β ℓ h a q H : ℝ}
    {F : Filtration ℝ≥0 m} {w I J : ι → Ω → ℝ} {t x : ι → ℝ}

variable {M : ι → ℝ≥0 → Ω → ℝ}

/-- A separate null set for each deterministic radius is sufficient.
The possible last occupied distances are a finite list. -/
theorem simultaneous_balls {r₀ : ℝ} (d : ι → ℝ) (w : ι → Ω → ℝ)
    (hC : 0 < C) (hr : 0 ≤ r₀) (hu : r₀ ≤ 2) (diam : ∀ f, d f ≤ 2)
    (balls : ∀ R : ℝ, r₀ ≤ R → R ≤ 2 → ∀ᵐ u ∂P,
      ballMass d (fun f => w f u) R ≤ C*R^β) (hβ : 0 ≤ β) :
    ∀ᵐ u ∂P, ∀ R : ℝ, r₀ ≤ R → R ≤ 2 →
      ballMass d (fun f => w f u) R ≤ C*R^β := by
  classical
  filter_upwards [ae_all_iff.mpr fun f : ι => balls (max r₀ (d f)) (le_max_left _ _)
    (max_le hu (diam f))] with u h R lo _
  let S := Finset.univ.filter (fun f => d f ≤ R)
  by_cases he : S.Nonempty
  · obtain ⟨i,hi,top⟩ := S.exists_max_image d he
    have hi' : d i ≤ R := (Finset.mem_filter.mp hi).2
    have cap := max_le lo hi'
    have eq (f : ι) : d f ≤ R ↔ d f ≤ max r₀ (d i) := by
      exact ⟨fun hf => (top f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)).trans
        (le_max_right _ _), fun hf => hf.trans cap⟩
    unfold ballMass
    simp_rw [eq]
    exact (h i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_of_le_left hr) cap hβ) hC.le)
  · have empty (f : ι) : ¬ d f ≤ R :=
      fun hf => he ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
    have rn := hr.trans lo
    simp only [ballMass,empty,ite_false,Finset.sum_const_zero]
    positivity

/-- We allow arbitrary success variables in [0,1], in particular indicators.
The martingale is used only between its own label time and T=2. -/
structure Inputs (P : Measure Ω) (F : Filtration ℝ≥0 m) (h B C β : ℝ)
    (t x : ι → ℝ) (w I : ι → Ω → ℝ) (M : ι → ℝ≥0 → Ω → ℝ) : Prop where
  weight_meas : ∀ e, Measurable[F (t e).toNNReal] (w e)
  weight_bd : ∀ e, ∀ᵐ u ∂P, 0 ≤ w e u ∧ w e u ≤ B
  ball : ∀ e R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ u ∂P,
    ballMass (distance t x e) (fun f => w f u) R ≤ C*R^β
  indicator : ∀ e, Measurable (I e)
  success_bd : ∀ e, ∀ᵐ u ∂P, 0 ≤ I e u ∧ I e u ≤ 1
  success : ∀ e, ∀ᵐ u ∂P, P[I e | F (t e).toNNReal] u ≤ C * B
  terminal : ∀ e, Integrable (M e 2) P
  nonneg : ∀ e, ∀ᵐ u ∂P, 0 ≤ M e 2 u
  initial : ∀ e, ∀ᵐ u ∂P, M e (t e).toNNReal u ≤ C * B
  mart : ∀ e, P[M e 2 | F (t e).toNNReal] =ᵐ[P] M e (t e).toNNReal

def bound (C A β p : ℝ) :=
  let L := C * 2^β
  let V := (series C β p + L) * (C * L)
  C * (C * L) + A * (V + V)

set_option maxHeartbeats 1400000 in
/-- The finite-grid estimate, uniform over the label count, terminal
martingales, field, filtration and h. A is the far-pair constant. -/
theorem finite_grid (hC : 0 < C) (hA : 0 ≤ A) (hp : 0 < p) (gap : p < β)
    (hb : 0 < B) (hl : 0 < ℓ) (ul : ℓ ≤ 1) (rl : Real.sqrt h ≤ ℓ)
    (scale : ℓ^p = B)
    (ht : ∀ e, t e ∈ Icc (5/4:ℝ) (3/2)) (hx : ∀ e, x e ∈ Icc (-1:ℝ) 1)
    (data : Inputs P F h B C β t x w I M)
    (far : FarPairs P t x w I (fun e => M e 2) B ℓ p A) :
    Integrable (fun u => (∑ e, w e u/B * I e u)^2) P ∧
      (∫ u, (∑ e, w e u/B * I e u)^2 ∂P) ≤ bound C A β p := by
  let z := weighted B w I
  let y := weighted B w (fun e => M e 2)
  let kn := fun e f => nearPrice ℓ B (distance t x e f)
  let kf := fun e f => farPrice ℓ p (distance t x e f)
  have mw (f) : Measurable (w f) :=
    (data.weight_meas f).mono (F.le _) le_rfl
  have ii (e) : Integrable (I e) P :=
    (integrable_const (1:ℝ)).mono' (data.indicator e).aestronglyMeasurable
      ((data.success_bd e).mono fun u h => (Real.norm_of_nonneg h.1).le.trans h.2)
  have isuc (e) := endpoint_mean (F.le _) hb (data.weight_meas e)
    (data.weight_bd e) (ii e) (data.success e)
  have imass (e) := endpoint_mean (F.le _) hb (data.weight_meas e)
    (data.weight_bd e) (data.terminal e) (((data.mart e).and (data.initial e)).mono
      fun u h => h.1.trans_le h.2)
  have iw (e) := (isuc e).1
  have iz (e) : Integrable (z e) P := (isuc e).2.1
  have iy (e) : Integrable (y e) P := (imass e).2.1
  have bz := weighted_bd hb data.weight_bd data.success_bd
  have yn (e) : ∀ᵐ u ∂P, 0 ≤ y e u := weighted_nn hb data.weight_bd data.nonneg e
  have diam := diameter t x ht hx
  have balls (e : ι) : ∀ᵐ u ∂P, ∀ R : ℝ, ℓ ≤ R → R ≤ 2 →
      ballMass (distance t x e) (fun f => w f u) R ≤ C*R^β := by
    have s := simultaneous_balls (distance t x e) w hC (Real.sqrt_nonneg h)
      (rl.trans (ul.trans (by norm_num))) (diam e) (data.ball e) (hp.trans gap).le
    exact s.mono fun _ h R hr => h R (rl.trans hr)
  have total : ∀ᵐ u ∂P, ∑ f, w f u ≤ C * 2^β := by
    by_cases ne : Nonempty ι
    · obtain ⟨e⟩ := ne
      exact (balls e).mono fun u h => total_row ul _ _ (diam e) h
    · have : IsEmpty ι := ⟨fun e => ne ⟨e⟩⟩
      filter_upwards with u
      rw [Finset.sum_of_isEmpty]
      positivity
  have nr (e) : ∀ᵐ u ∂P, ∑ f, kn e f * w f u ≤ C :=
    (balls e).mono fun u h => near_row hl ul gap hC hb scale _ _ h
  have fr (e) : ∀ᵐ u ∂P, ∑ f, kf e f * w f u ≤ series C β p + C * 2^β := by
    filter_upwards [balls e, ae_all_iff.mpr data.weight_bd] with u h b
    exact far_row hl ul hp gap hC _ _ (diam e) (fun f => (b f).1) h
  have nsum := charges hC.le hC.le mw data.weight_bd iw total iz
    (fun e => (bz e).mono fun _ h => h.1) (fun e => (isuc e).2.2) nr
  have fsum := charges hC.le (add_nonneg (series_pos hC gap).le (show 0 ≤ C * 2^β by positivity))
    mw data.weight_bd iw total iy yn (fun e => (imass e).2.2) fr
  obtain ⟨int,eq⟩ := square_sum iz bz
  exact ⟨int,eq.trans_le (sum_pairs hA
    (pair_charge hb hl hA mw data.weight_bd data.success_bd data.nonneg iz far) nsum fsum)⟩

/-- Original lattice, exponents and T=2. The uniform bound is chosen
before the scale, probability space, weights and success variables. For
any smallness threshold in the far estimate intersect its range with h≤1. -/
theorem pair_moment (hC : 0 < C) (hA : 0 ≤ A)
    (ha : 0 < a) (hH : a < H) (hq : 2 < q) (gap : q*H < β) :
    ∃ L : ℝ, 0 < L ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ 1 →
      letI : Fintype (labels h) := (finite_labels hh).fintype
      let t := fun e : labels h => e.val.1
      let x := fun e : labels h => e.val.2
      let B := h^a
      let p := q*H
      let ℓ := B^(1/p)
      ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} {w I : labels h → Ω → ℝ} {M : labels h → ℝ≥0 → Ω → ℝ},
        Inputs P F h B C β t x w I M →
        FarPairs P t x w I (fun e => M e 2) B ℓ p A →
        Integrable (fun u => (∑ e, w e u / B * I e u)^2) P ∧
          (∫ u, (∑ e, w e u / B * I e u)^2 ∂P) ≤ L := by
  refine ⟨bound C A β (q*H),?_,?_⟩
  · have := series_pos hC gap
    dsimp only [bound]
    positivity
  intro h hh sh
  letI : Fintype (labels h) := (finite_labels hh).fintype
  dsimp only
  intro Ω m P ip F w I M data far
  obtain ⟨hp,hb,hl,ul,rl,scale⟩ := cutoff hh sh ha hH hq
  exact finite_grid hC hA hp gap hb hl ul rl scale
    (fun e : labels h => e.property.1) (fun e : labels h => e.property.2.1) data far

end SHEUnified.PairFive
