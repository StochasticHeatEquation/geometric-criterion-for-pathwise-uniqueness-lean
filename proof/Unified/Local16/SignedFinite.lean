import Unified.Local16.Continue
import Unified.ResolvePoissonFinite

/-!
Finite deterministic windows, under the *original* Poisson law. The
nonnegative-kernel Laplace identity is used only for g - r on the window
when r is below the lower bound of g. Continuing each past-event integral
back to r = 0 removes the sign restriction without changing the filtration.
-/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal Nat
noncomputable section
namespace Unified.Local16.Signed

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  (D : MarkedPRM a P F) {g : Ω × Point → ℝ}

theorem count_exp (A : Window a) (s : ℝ) :
    Integrable (fun ω => Real.exp (s * (D.count A ω : ℝ))) P := by
  let r := (intensity a A.carrier).toNNReal
  have hi : Integrable (fun n : ℕ => Real.exp (s * n)) (P.map (D.count A)) := by
    rw [D.law, integrable_poissonMeasure_iff]
    have h := ((NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp s)).mul_left
      (Real.exp (-(r : ℝ)))).summable
    refine h.congr fun n => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm s, Real.exp_natCast_mul, mul_pow]
    dsimp [r]
    ring
  exact hi.comp_measurable (D.measurable A)

/-- One deterministic window for the entire time evolution. -/
structure Data (a : Index) (F : Filtration ℝ≥0 m) where
  g : Ω × Point → ℝ
  A : Window a
  M : ℝ
  pred : MarkedPredictable F g
  bound : ∀ p, ‖g p‖ ≤ M
  supp : ∀ p, p.2 ∉ A.carrier → g p = 0

namespace Data
variable (d : Data a F)

theorem simple : SimpleWindow a F d.g := ⟨d.pred, ⟨_, d.bound⟩, d.A, d.supp⟩

def window (t : ℝ≥0) := d.A.take (before t) (before_meas t)

def shift (r : ℝ) (p : Ω × Point) := d.g p - d.A.carrier.indicator (fun _ => r) p.2

theorem shift_support (r : ℝ) (p : Ω × Point) (hp : p.2 ∉ d.A.carrier) :
    d.shift r p = 0 := by simp [shift, d.supp p hp, hp]

theorem shift_simple (r : ℝ) : SimpleWindow a F (d.shift r) := by
  suffices h : SimpleWindow a F (fun p : Ω × Point => d.A.carrier.indicator (fun _ => r) p.2)
    from d.simple.sub h
  refine ⟨?_, ⟨|r|, ?_⟩, d.A, fun _ hp => indicator_of_notMem hp _⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
      apply measurable_of_Ioi
      intro s
      convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
      ext p
      simp
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
      (ht.comp measurable_fst).prodMk measurable_snd
    exact (measurable_const.indicator d.A.measurable).comp hm
  · intro p
    by_cases hp : p.2 ∈ d.A.carrier <;> simp [hp, Real.norm_eq_abs, abs_nonneg]

theorem shift_nonneg {r : ℝ} (hr : r < -d.M) (p : Ω × Point) : 0 ≤ d.shift r p := by
  by_cases hp : p.2 ∈ d.A.carrier
  · rw [shift, indicator_of_mem hp, sub_nonneg]
    have h := d.bound p
    rw [Real.norm_eq_abs] at h
    exact hr.le.trans (abs_le.mp h).1
  · rw [d.shift_support r p hp]

theorem exp_bound (ω : Ω) (p : Point) : ‖Real.exp (-d.g (ω,p))‖ ≤ Real.exp d.M := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using d.bound (ω,p))

theorem exp_int (ω : Ω) (t : ℝ≥0) :
    IntegrableOn (fun p => Real.exp (-d.g (ω,p))) (d.window t).carrier (intensity a) := by
  have hm := d.pred.measurable.comp (measurable_prodMk_left (x := ω))
  exact (integrableOn_const (C := Real.exp d.M) (d.window t).finite).mono'
    hm.neg.exp.aestronglyMeasurable (ae_of_all _ (d.exp_bound ω))

def offset (t : ℝ≥0) (ω : Ω) :=
  -(∫ p in (d.window t).carrier, d.g (ω,p) ∂D.N ω) + (intensity a).real (d.window t).carrier

def charge (t : ℝ≥0) (ω : Ω) :=
  -(∫ p in (d.window t).carrier, Real.exp (-d.g (ω,p)) ∂intensity a)

variable [F.IsComplete P]

theorem measurable_offset (t : ℝ≥0) : Measurable (d.offset D t) := by
  have he : d.offset D t = fun ω => -(D.value d.g t ω +
      ∫ p in before t, d.g (ω,p) ∂intensity a) + (intensity a).real (d.window t).carrier := by
    funext ω
    rw [offset, MarkedPRM.value, raw, before, sub_add_cancel]
    rw [cut d.A {q : Point | q.1 ≤ t} (N := D.N ω) (f := fun p => d.g (ω,p))
      (fun p hp => d.supp (ω,p) hp)]
    rfl
  rw [he]
  have hi := (d.pred.measurable.stronglyMeasurable.integral_prod_right'
    (ν := (intensity a).restrict (before t))).measurable
  exact ((((D.value_adapted d.simple t).mono (F.le t) le_rfl).add hi).neg).add_const _

def transform (t : ℝ≥0) : Transform P where
  x := d.offset D t
  n ω := D.count (d.window t) ω
  b := d.charge t
  B := Real.exp d.M * (intensity a).real (d.window t).carrier
  mx := d.measurable_offset D t
  mn := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (D.measurable (d.window t))
  mb := ((d.pred.measurable.neg.exp.stronglyMeasurable.integral_prod_right'
    (ν := (intensity a).restrict (d.window t).carrier)).measurable).neg
  nonneg ω := Nat.cast_nonneg _
  bounded ω := by
    rw [charge, abs_neg, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (d.window t).finite)
      (fun p _ => d.exp_bound ω p)
  moments R := by
    let W := d.window t
    have hi := (count_exp D W (d.M + R)).const_mul (Real.exp ((intensity a).real W.carrier))
    have hm : Measurable (fun ω => (D.count W ω : ℝ)) := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (D.measurable W)
    refine hi.mono' (((d.measurable_offset D t).add (hm.const_mul R)).exp).aestronglyMeasurable ?_
    filter_upwards [D.version W] with ω hw
    have hf : D.N ω W.carrier < ∞ := by rw [hw]; finiteness
    have he := norm_setIntegral_le_of_norm_le_const (f := fun p => d.g (ω,p)) hf
      (fun p _ => d.bound (ω,p))
    rw [Real.norm_eq_abs, measureReal_def, hw, ENNReal.toReal_natCast] at he
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    unfold offset
    dsimp [W] at he ⊢
    linarith [neg_le_abs (∫ p in (d.window t).carrier, d.g (ω,p) ∂D.N ω)]

/-- Offsets in a left half-line bring the kernel into the range of
Laplace.finite_event. The stochastic and compensator integrals use the same window. -/
theorem shift_identity (t : ℝ≥0) {r : ℝ} (hr : r < -d.M) :
    (d.transform D t).weight r =ᵐ[P]
      Laplace.density a (d.shift r) (D.value (d.shift r)) t := by
  let W := d.window t
  filter_upwards [D.version W] with ω hw
  have hf : D.N ω W.carrier ≠ ∞ := by rw [hw]; finiteness
  have hj : IntegrableOn (fun p => d.g (ω,p)) W.carrier (D.N ω) := by
    refine (integrableOn_const (C := d.M) hf).mono'
      (d.pred.measurable.comp (measurable_prodMk_left (x := ω))).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => d.bound (ω,p)
  have he : (∫ p in before t, d.shift r (ω,p) ∂D.N ω) =
      (∫ p in W.carrier, d.g (ω,p) ∂D.N ω) - (D.count W ω : ℝ) * r := by
    rw [cut d.A _ (fun p hp => d.shift_support r (ω,p) hp)]
    have hh : (∫ p in W.carrier, r ∂D.N ω) = (D.count W ω : ℝ) * r := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hw, ENNReal.toReal_natCast]
    rw [← hh, ← integral_sub hj (integrableOn_const hf)]
    apply setIntegral_congr_fun W.measurable
    intro p hp
    simp only [shift, indicator_of_mem (show p ∈ d.A.carrier from hp.1)]
  have hb : (∫ p in before t, jump (d.shift r (ω,p)) ∂intensity a) =
      (intensity a).real W.carrier + Real.exp r * d.charge t ω := by
    rw [cut d.A _ (fun p hp => by simp [d.shift_support r (ω,p) hp])]
    have hh : (∫ _ in W.carrier, (1:ℝ) ∂intensity a) = (intensity a).real W.carrier := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← hh, charge, mul_neg, ← sub_eq_add_neg, ← integral_const_mul,
      ← integral_sub (integrableOn_const W.finite) ((d.exp_int ω t).const_mul _)]
    apply setIntegral_congr_fun W.measurable
    intro p hp
    simp only [jump, shift, indicator_of_mem (show p ∈ d.A.carrier from hp.1),
      show -(d.g (ω,p) - r) = r + -d.g (ω,p) by ring, Real.exp_add]
  rw [density_value D (d.shift_simple r) (d.shift_nonneg hr), he, hb]
  change Real.exp (d.offset D t ω + r * (D.count W ω : ℝ) + Real.exp r * d.charge t ω) = _
  unfold offset
  dsimp [W]
  ring_nf

theorem signed_event {s t : ℝ≥0} (hst : s ≤ t)
    {E : Set Ω} (hE : MeasurableSet[F s] E) :
    (∫ ω in E, (d.transform D t).weight 0 ω ∂P) =
      ∫ ω in E, (d.transform D s).weight 0 ω ∂P := by
  apply Transform.continue_event _ _ _ (-d.M)
  intro r hr
  rw [integral_congr_ae (ae_restrict_of_ae (d.shift_identity D t hr)),
    integral_congr_ae (ae_restrict_of_ae (d.shift_identity D s hr))]
  exact finite_event D (d.shift_simple r) (d.shift_nonneg hr) hst hE

theorem density_eq (t : ℝ≥0) :
    Laplace.density a d.g (D.value d.g) t = (d.transform D t).weight 0 := by
  funext ω
  let W := d.window t
  have hs (p : Point) (hp : p ∉ d.A.carrier) : d.g (ω,p) = 0 := d.supp (ω,p) hp
  have ha : area a d.g t ω =
      ((∫ p in W.carrier, Real.exp (-d.g (ω,p)) ∂intensity a) -
        (intensity a).real W.carrier) + (∫ p in W.carrier, d.g (ω,p) ∂intensity a) := by
    have hi : IntegrableOn (fun p => d.g (ω,p)) W.carrier (intensity a) :=
      (section_int d.simple ω).integrableOn
    have hj : IntegrableOn (fun _ => (1:ℝ)) W.carrier (intensity a) :=
      integrableOn_const W.finite
    have hk : (∫ _ in W.carrier, (1:ℝ) ∂intensity a) = (intensity a).real W.carrier := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [area, cut d.A _ (fun p hp => by simp [hs p hp]), ← hk,
      ← integral_sub (d.exp_int ω t) hj, ← integral_add (f := fun p => Real.exp (-d.g (ω,p)) - 1) ((d.exp_int ω t).sub hj) hi]
    rfl
  rw [Laplace.density, ha, MarkedPRM.value, raw,
    cut d.A _ (N := D.N ω) hs, cut d.A _ (N := intensity a) hs]
  simp only [Transform.weight, transform, offset, charge, W, window, Window.take, before,
    Real.exp_zero, zero_mul, one_mul]
  congr 1
  ring

theorem martingale : Martingale (Laplace.density a d.g (D.value d.g)) F P := by
  have hm (t) := density_meas D d.simple t
  have hi (t) : Integrable (Laplace.density a d.g (D.value d.g) t) P := by
    rw [d.density_eq D t]
    exact (d.transform D t).weight_int 0
  refine ⟨fun t => (hm t).stronglyMeasurable, ?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hm s).aestronglyMeasurable).symm
  intro E hE _
  rw [d.density_eq D s, d.density_eq D t]
  exact (d.signed_event D hst hE).symm

theorem initial (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    (∫ ω in E, Laplace.density a d.g (D.value d.g) t ω ∂P) = P.real E := by
  rw [← (d.martingale D).setIntegral_eq (show 0 ≤ t from bot_le) hE]
  have hz := (D.value_ae d.simple 0).trans (D.process_zero d.pred d.simple.square)
  calc
    _ = ∫ _ in E, (1:ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hz] with ω hω
      simp [Laplace.density, hω, area_zero]
    _ = _ := by simp

end Data
end Unified.Local16.Signed
