import Unified.Theory10.Causal
import Unified.Theory10.Windows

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
variable {X Y Z : ℝ≥0 → Ω → Space} {H : ℝ≥0 → Ω → ℝ → Space}

omit m in
theorem marked_support (hs : ∀ s ω y, y ∉ U → H s ω y = 0)
    (i : Conv.indices) : markedSlice (fun ω s y => component Conv.basis H i s ω y) 0 S (bandSet U (Ioi 0)) =
      markedSlice (fun ω s y => component Conv.basis H i s ω y) 0 S univ := by
    funext z
    simp only [markedSlice,univ_inter,indicator,mem_inter_iff]
    by_cases hz : z.2 ∈ bandSet U (Ioi 0)
    · simp [hz]
    by_cases hy : z.2.2.1 ∈ U
    · have hm : z.2.2.2 ≤ 0 := le_of_not_gt (fun hp => hz ⟨hy,hp⟩)
      simp [max_eq_right hm]
    simp [component,hs _ _ _ hy]

theorem univ_band (hs : ∀ s ω y, y ∉ U → H s ω y = 0)
    (hx : Jump Conv.basis D H 0 S univ X) :
    Jump Conv.basis D H 0 S (bandSet U (Ioi 0)) X := by
  refine ⟨hx.1,hx.2.1,fun i => ?_⟩
  rw [marked_support (S := S) hs i]
  exact hx.2.2 i

theorem band_univ (hs : ∀ s ω y, y ∉ U → H s ω y = 0)
    (hx : Jump Conv.basis D H 0 S (bandSet U (Ioi 0)) X) :
    Jump Conv.basis D H 0 S univ X := by
  refine ⟨hx.1,hx.2.1,fun i => ?_⟩
  rw [← marked_support (S := S) hs i]
  exact hx.2.2 i

variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
include hu hc in
omit [IsProbabilityMeasure P] in
theorem drive_mem (hp : PredictableField F u) (hf : Square P T univ u) (hS : S ≤ T) :
    Square P S U (drive A S c u) := by
  have hx := vec_meas (drive_pred A hc hp S)
  filter_upwards [hf] with ω hw
  have hy : MemLp (vecTest u ω) 2 (box S univ) := hw.mono_measure (box_mono hS univ)
  have hz : ∀ᵐ p ∂box 0 univ, vecTest u ω p = 0 := by simp [zero_box]
  have he := drive_bound hu A hc hS (show S ≤ 0 + S by simp) hz
  have hi : power S univ u ω ≠ ∞ := by
    rw [power,← lp_sq hy.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hy.eLpNorm_lt_top.ne
  have hm : Measurable (vecTest (drive A S c u) ω) := hx.comp measurable_prodMk_left
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  exact he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hi))

/-- At each deterministic horizon S this is a space-time mild identity.
The same field G contains the common start and source convolutions. -/
def Capped (A : Heat) (T : ℝ≥0) (U : Set ℝ) (R : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  PredictableField F u ∧ Square P T univ u ∧
  ∀ S ≤ T, ∃ X, Jump Conv.basis D (drive A S c u) 0 S (bandSet U (Ioc 0 R)) X ∧
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S,
      slice u ω p = G ω p + (X S ω - vectorDrift a S U R (drive A S c u) ω : Space) p

variable [F.IsComplete P] [F.IsRightContinuous] {G : Ω → ℝ × ℝ → ℝ}

include hu hb hm hc in
theorem common_full (hr : M ≤ R) (hu' : Capped D A T U R c u G) (hS : S ≤ T) :
    ∃ X, Jump Conv.basis D (drive A S c u) 0 S univ X ∧
      ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm), ∀ᵐ p ∂Clock.spaceTime S,
        slice u ω p = G ω p + X S ω p := by
  obtain ⟨I,hi,he⟩ := hu'.2.2 S hS
  have hp := drive_pred A hc hu'.1 S
  have hs := drive_supp A hc S u
  have hf := drive_mem hu A hc hu'.1 hu'.2.1 hS
  obtain ⟨X,hx⟩ := jump_exists Conv.basis D hp MeasurableSet.univ (jump_clock hu hb a hs hf)
  refine ⟨X,hx,?_⟩
  have hh := vector_corrected D hu hb (hm.trans_le hr) Conv.basis hp hf hi (univ_band D hs hx)
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  filter_upwards [hac.ae_le hh,hac.ae_le he,cap_absent D hu hb hm hS hr] with ω hw hz hn
  rw [hw S le_rfl hn]
  exact hz

/-- A common full convolution equation under a given law. The stochastic
integrals retain their original P construction. -/
def Under (Q : Measure Ω) (A : Heat) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  PredictableField F u ∧ Square P T univ u ∧
  ∀ S ≤ T, ∃ X, Jump Conv.basis D (drive A S c u) 0 S univ X ∧
    ∀ᵐ ω ∂Q, ∀ᵐ p ∂Clock.spaceTime S, slice u ω p = G ω p + X S ω p

include hu hb hm hc in
theorem cap_under (hr : M ≤ R) (hx : Capped D A T U R c u G) :
    Under D (capMeasure D (upperBand a T hu hb hm)) A T c u G :=
  ⟨hx.1,hx.2.1,fun _ hS => common_full D hu hb hm A hc hr hx hS⟩

end Unified.Theory10
