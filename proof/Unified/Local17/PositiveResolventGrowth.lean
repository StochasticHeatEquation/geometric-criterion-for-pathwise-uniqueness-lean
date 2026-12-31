import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith

/-!
The growth step in 25b7dffd, components/positive-resolvent-divergence-proof.tex.
The separate statement is in f286a45f, candidates.diff, positive-resolvent-growth.
The kernel need not be Markov or finite.  The nonnegative integral in the
hypothesis is extended-valued, so its equality to a finite number entails
integrability.  All iterated real integrals used for the radius are justified.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Unified.Local17

variable {E : Type*}

/-- The real supremum is used only for bounded relative values. -/
def weightedNorm (V f : E → ℝ) : ℝ := ⨆ x, |f x| / V x

def HasWeightedNorm (V f : E → ℝ) (G : ℝ) : Prop :=
  IsLUB (range fun x => |f x| / V x) G

theorem HasWeightedNorm.bound {V f : E → ℝ} {G : ℝ} (h : HasWeightedNorm V f G)
    (hV : ∀ x, 0 < V x) (x : E) : |f x| ≤ G * V x :=
  (div_le_iff₀ (hV x)).mp (h.1 (mem_range_self x))

theorem HasWeightedNorm.eq [Nonempty E] {V f : E → ℝ} {G : ℝ}
    (h : HasWeightedNorm V f G) : weightedNorm V f = G :=
  (isLUB_ciSup (show BddAbove (range fun x => |f x| / V x) from ⟨G, h.1⟩)).unique h

/-- There is no division by a. The same estimate works for a = 0. -/
theorem rootLimit_le {w : ℕ → ℝ} {a G r : ℝ} (hG : 0 < G) (ha : 0 ≤ a)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ G * a ^ n)
    (hr : Tendsto (fun n : ℕ => w n ^ ((n : ℝ)⁻¹)) atTop (𝓝 r)) :
    0 ≤ r ∧ r ≤ a := by
  have hroot : Tendsto (fun n : ℕ => G ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := G)).rpow
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl hG.ne')
  refine ⟨ge_of_tendsto hr (.of_forall fun n => Real.rpow_nonneg (hw n).1 _), ?_⟩
  have hb : Tendsto (fun n : ℕ => G ^ ((n : ℝ)⁻¹) * a) atTop (𝓝 a) := by
    simpa only [one_mul] using hroot.mul_const a
  apply le_of_tendsto_of_tendsto hr hb
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  calc
    _ ≤ (G * a ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (hw n).1 (hw n).2 (by positivity)
    _ = _ := by rw [Real.mul_rpow hG.le (pow_nonneg ha n), Real.pow_rpow_inv_natCast ha hn.ne']

theorem rootLimit_zero {w : ℕ → ℝ} {G r : ℝ} (hG : 0 < G)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ G * (0 : ℝ) ^ n)
    (hr : Tendsto (fun n : ℕ => w n ^ ((n : ℝ)⁻¹)) atTop (𝓝 r)) :
    r = 0 := by
  obtain ⟨lo, hi⟩ := rootLimit_le hG le_rfl hw hr
  exact le_antisymm hi lo

variable [MeasurableSpace E]

def act (P : Kernel E E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f y ∂P x

theorem measurable_act {P : Kernel E E} {f : E → ℝ} (hf : Measurable f) :
    Measurable (act P f) :=
  hf.stronglyMeasurable.integral_kernel.measurable

/-- Positivity and domination justify every integral before the next iteration. -/
theorem iterate_bound {P : Kernel E E} {V g : E → ℝ} {a : ℝ} (hV : Measurable V)
    (h0 : ∀ x, 0 ≤ V x) (hVg : ∀ x, V x ≤ g x)
    (hi : ∀ x, Integrable g (P x)) (ha : 0 ≤ a)
    (hPg : ∀ x, act P g x ≤ a * g x) (n : ℕ) :
    Measurable ((act P)^[n] V) ∧
      ∀ x, (0 ≤ (act P)^[n] V x ∧ (act P)^[n] V x ≤ a ^ n * g x) ∧
        Integrable ((act P)^[n] V) (P x) := by
  suffices s : Measurable ((act P)^[n] V) ∧
      ∀ x, 0 ≤ (act P)^[n] V x ∧ (act P)^[n] V x ≤ a ^ n * g x by
    exact ⟨s.1, fun x => ⟨s.2 x, ((hi x).const_mul (a ^ n)).mono_nonneg
      s.1.aestronglyMeasurable (ae_of_all _ fun y => (s.2 y).1)
        (ae_of_all _ fun y => (s.2 y).2)⟩⟩
  induction n with
  | zero => exact ⟨hV, fun x => ⟨h0 x, by simpa using hVg x⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨measurable_act ih.1, fun x => ⟨integral_nonneg (fun y => (ih.2 y).1), ?_⟩⟩
    calc
      _ ≤ ∫ y, a ^ n * g y ∂P x :=
        integral_mono_of_nonneg (ae_of_all _ fun y => (ih.2 y).1)
          ((hi x).const_mul _) (ae_of_all _ fun y => (ih.2 y).2)
      _ = a ^ n * act P g x := integral_const_mul _ _
      _ ≤ a ^ n * (a * g x) := mul_le_mul_of_nonneg_left (hPg x) (pow_nonneg ha n)
      _ = _ := by rw [pow_succ, mul_assoc]

/-- Positive resolvent growth, with G the finite weighted norm (least upper
bound). No lower bound on r other than that deduced from its limit is used. -/
theorem positive_resolvent_growth [Nonempty E] {P : Kernel E E} {V g : E → ℝ}
    {G l r : ℝ} (mV : Measurable V) (hV : ∀ x, 0 < V x) (mg : Measurable g)
    (hVg : ∀ x, V x ≤ g x) (hG : HasWeightedNorm V g G)
    (hr : Tendsto (fun n : ℕ => weightedNorm V ((act P)^[n] V) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 r)) (hl : r < l)
    (hPg : ∀ x, (∫⁻ y, ENNReal.ofReal (g y) ∂P x) = ENNReal.ofReal (l * (g x - V x))) :
    l / (l - r) ≤ G := by
  have hg (x) : 0 ≤ g x := (hV x).le.trans (hVg x)
  have gb (x) : g x ≤ G * V x := (le_abs_self _).trans (hG.bound hV x)
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have G1 : 1 ≤ G := (mul_le_mul_iff_left₀ (hV x₀)).mp
    (by simpa only [one_mul] using (hVg x₀).trans (gb x₀))
  have Gp : 0 < G := zero_lt_one.trans_le G1
  have hi (x) : Integrable g (P x) := by
    apply (lintegral_ofReal_ne_top_iff_integrable mg.aestronglyMeasurable (ae_of_all _ hg)).mp
    rw [hPg]
    exact ENNReal.ofReal_ne_top
  have w0 (n : ℕ) : 0 ≤ weightedNorm V ((act P)^[n] V) := by
    unfold weightedNorm
    exact Real.iSup_nonneg fun x => div_nonneg (abs_nonneg _) (hV x).le
  have r0 : 0 ≤ r := ge_of_tendsto hr
    (.of_forall fun n => Real.rpow_nonneg (w0 n) _)
  have lp := r0.trans_lt hl
  let a := l * (1 - G⁻¹)
  have ha : 0 ≤ a := mul_nonneg lp.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ G1))
  have hsub (x) : act P g x ≤ a * g x := by
    have h : G⁻¹ * g x ≤ V x := (inv_mul_le_iff₀ Gp).mpr (gb x)
    unfold act a
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg) mg.aestronglyMeasurable,
      hPg, ENNReal.toReal_ofReal (mul_nonneg lp.le (sub_nonneg.mpr (hVg x))),
      mul_assoc, sub_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) lp.le
  have wup (n : ℕ) : weightedNorm V ((act P)^[n] V) ≤ G * a ^ n := by
    have h := iterate_bound mV (fun x => (hV x).le) hVg hi ha hsub n
    apply ciSup_le
    intro x
    rw [abs_of_nonneg (h.2 x).1.1, div_le_iff₀ (hV x), mul_comm G, mul_assoc]
    exact (h.2 x).1.2.trans (mul_le_mul_of_nonneg_left (gb x) (pow_nonneg ha n))
  have ra := (rootLimit_le Gp ha (fun n => ⟨w0 n, wup n⟩) hr).2
  have h := mul_le_mul_of_nonneg_right ra Gp.le
  unfold a at h
  rw [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ Gp.ne'] at h
  apply (div_le_iff₀ (sub_pos.mpr hl)).mpr
  linarith

end Unified.Local17
