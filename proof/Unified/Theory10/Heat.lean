import Unified.Theory10.Energy
import Unified.LipJump

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- An output atom lives in the same space-time Hilbert space for either
domain. A killed atom is extended by zero. -/
structure Heat where
  atom : ℝ≥0 → ℝ≥0 → ℝ → Space
  meas : ∀ t, Measurable (Function.uncurry (atom t))
  dom : ∀ t s y, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
    ‖atom t s y p‖ ≤ ‖Conv.atom t s y p‖

def freeHeat : Heat := ⟨Conv.atom,measurable_atom,fun _ _ _ => ae_of_all _ fun _ => le_rfl⟩

theorem Heat.le (A : Heat) {r d S s : ℝ≥0} (y : ℝ) (hs : r ≤ s) (ht : S ≤ r + d) :
    ‖A.atom S s y‖ ≤ heatNorm d := by
  refine le_trans ?_ (atom_le y hs ht)
  rw [Lp.norm_def,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
    (eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable (A.dom S s y))

theorem Heat.late (A : Heat) {t s S : ℝ≥0} (y : ℝ) (ht : t < s) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≤ (t:ℝ) → A.atom S s y p = 0 := by
  filter_upwards [A.dom S s y,atom_ae S s y] with p hp he
  intro h
  rw [he,ite_eq_right (fun hz => (not_lt.mpr (h.trans (NNReal.coe_le_coe.mpr ht.le))) hz.1),
    norm_zero] at hp
  exact norm_le_zero_iff.mp hp

structure Multiplier (F : Filtration ℝ≥0 m) (U : Set ℝ)
    (c : ℝ≥0 → Ω → ℝ → ℝ) (L : ℝ) : Prop where
  pred : PredictableField F c
  nonneg : 0 ≤ L
  bound : ∀ s ω y, ‖c s ω y‖ ≤ L
  supp : ∀ s ω y, y ∉ U → c s ω y = 0

def drive (A : Heat) (S : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if 0 < s then (c s ω y * u s ω y) • A.atom S s y else 0

variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
include hc

theorem drive_pred (h : PredictableField F u) (S : ℝ≥0) : Pred F (drive A S c u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  have hk := (A.meas S).comp (ht.prodMk measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    ((Measurable.mul hc.pred h).smul hk) measurable_const

theorem drive_supp (S : ℝ≥0) (u : ℝ≥0 → Ω → ℝ → ℝ) :
    ∀ s ω y, y ∉ U → drive A S c u s ω y = 0 := by
  intro s ω y hy
  simp [drive,hc.supp _ _ _ hy]

include hu in
theorem drive_bound {r d : ℝ≥0} (hS : S ≤ T) (hd : S ≤ r+d) {ω : Ω}
    (hz : ∀ᵐ p ∂box r univ, vecTest u ω p = 0) :
    power S U (drive A S c u) ω ≤
      ENNReal.ofReal (L ^ 2 * heatNorm T * heatNorm d) * power S univ u ω := by
  unfold power
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : box S U ≤ box S univ :=
    Measure.restrict_mono_set _ (show Ioc 0 S ×ˢ U ⊆ Ioc 0 S ×ˢ (univ : Set ℝ) from
      fun _ e => ⟨e.1,trivial⟩)
  refine le_trans ?_ (lintegral_mono' hm le_rfl)
  have he := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hz
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (measurableSet_Ioc.prod hu)] with p hp hmem
  have hle : ‖vecTest (drive A S c u) ω p‖ ^ 2 ≤
      (L ^ 2 * heatNorm T * heatNorm d) * ‖vecTest u ω p‖ ^ 2 := by
    by_cases hr : p.1 ≤ r
    · have hw : u p.1 ω p.2 = 0 := hp ⟨⟨hmem.1.1,hr⟩,trivial⟩
      simp [vecTest,drive,hw]
    have ht := A.le p.2 (show (0:ℝ≥0) ≤ p.1 from bot_le)
      (show S ≤ 0 + T by simpa using hS)
    have hdt := A.le p.2 (le_of_not_ge hr) hd
    rw [vecTest,drive,ite_eq_left hmem.1.1,norm_smul,norm_mul,mul_pow,mul_pow,vecTest]
    have h1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc.bound p.1 ω p.2) 2)
      (mul_le_mul ht hdt (norm_nonneg _) ((norm_nonneg _).trans ht))
      (by positivity) (sq_nonneg _)
    rw [← sq,← mul_assoc] at h1
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hnn : 0 ≤ L ^ 2 * heatNorm T * heatNorm d := by unfold heatNorm; positivity
  simpa only [ENNReal.ofReal_mul hnn,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using
    ENNReal.ofReal_le_ofReal hle

end Unified.Theory10
