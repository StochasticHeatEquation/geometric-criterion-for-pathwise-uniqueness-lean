import SchemeExternal
import Unified.Theory11.AtomicObservation14

/-! Finite Gaussian approximation for the actual measure of marks.
Neither an auxiliary marking nor a separate family of count versions is
required of the original space. The only bound on each index is positivity.
Only the observed pair is assumed to converge. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray


set_option maxHeartbeats 1800000

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}


theorem dot_physical_limit (W : WhiteNoise P F)
    (N : ∀ n, Ωn n → Measure Point)
    (hk : Tendsto k atTop atTop) (b : Scheme 2) (h : Admissible 2 γ)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (ctl : ∀ n, AtomicControl (Pn n) (k n) (N n) b γ (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (X n ω,physicalSheet (N n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P X Z (fun n => physicalSheet (N n) (physicalRate (k n))) (whiteSheet W)
        (fun n => physicalIntegral (k n) (N n) (physicalRate (k n)) b γ (u n)) hw.noise := by
  let Dn := fun n => packWhite ∘ physicalSheet (N n) (physicalRate (k n))
  let A := packWhite ∘ whiteSheet W
  let J := fun n => physicalIntegral (k n) (N n) (physicalRate (k n)) b γ (u n)
  have loc := represented_local coords hz hv
  obtain ⟨hw,hi⟩ := realized_white W b h.power h.sub hv loc
  have ha : ApproxLaw Pn P X Z Dn A J hw.noise := by
    intro T _ g hg ht
    have l : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop
        (fun ω => (Z ω,A ω)) Pn P := encode_law packWhite_cont law
    refine transport l (fun n => ((ctl n).2 T g hg ht).1)
      ((hw.noise_adapted hg T).mono (F.le _) le_rfl).aemeasurable
      gridIndex b h hg coords T hk ?_ ?_
    · intro ε hε η hη
      obtain ⟨d,hd,hmod⟩ := modulus_small (zero_lt_one.trans h.lower)
        (by norm_num : (2:ℝ≥0∞) ≠ ∞) hε hη
      exact ⟨d,hd,fun n => ((ctl n).2 T g hg ht).2 ε hε η d hmod⟩
    · intro ε hε η hη
      obtain ⟨d,hd,h1,hmod⟩ := white_small hε hη
      exact ⟨d,hd,change_paths b γ g coords hz hv (Or.inr ⟨rfl,rfl⟩)
        (white_accurate b h hv hw (white_record_full W) hg T hε h1 hmod)⟩
  exact ⟨hw,decode_law (e := packWhite) (d := Prod.fst ∘ unpack)
      (continuous_fst.comp unpack_cont) sheet_unpack ha⟩

theorem dot_original_limit (W : WhiteNoise P F)
    (M : ∀ n, Ωn n → Measure Point)
    (prm : ∀ n, SHEG14.V8.Observed (SHEG14.Selected.rate (k n)) (Pn n) (Fn n) (M n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (X n ω,originalSheet (M n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P X Z (fun n => originalSheet (M n) (physicalRate (k n))) (whiteSheet W)
        (fun n => originalIntegral (k n) (M n) (physicalRate (k n)) b γ (u n)) hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  have raw (n : ℕ) := (prm n).atom_law
  have hn (n) : (∀ᵐ ω ∂Pn n, originalMarks (M n ω)) ∧ originalMarks (physicalRate (k n)) := by
    obtain ⟨R,hR,D,d,e,_⟩ := physical_coupling
      (hp n) (raw n)
    exact projection_marks (π := Prod.fst) (R:=R) (N:=M n) D (hp n) d e
  have he (n) := (hn n).1.mono fun ω hω =>
    original_agrees (k n) (M n) (physicalRate (k n)) b γ (u n) ω hω (hn n).2
  have hs (n) : originalSheet (M n) (physicalRate (k n)) =ᵐ[Pn n]
      physicalSheet (M n) (physicalRate (k n)) := (he n).mono fun _ e => e.1
  obtain ⟨hw,hL⟩ := dot_physical_limit W M hk b h hu hx
    (fun n => control_of_physical_law (hp n) (raw n) b h (hu n) (hx n)) hv hz
    (pair_law_congr law hs EventuallyEq.rfl)
  refine ⟨hw,?_⟩
  intro T hT g hg0 ht
  refine (hL T hT g hg0 ht).congr (fun n => ?_) EventuallyEq.rfl
  filter_upwards [he n] with ω hω
  exact Prod.ext (Prod.ext rfl hω.1.symm) (hω.2 g).symm



theorem gaussian_observed_on_Q (W : WhiteNoise P F)
    (M : ∀ n, Ωn n → Measure Point)
    (prm : ∀ n, SHEG14.V8.Observed (SHEG14.Selected.rate (k n)) (Pn n) (Fn n) (M n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (X n ω,originalSheet (M n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      ∀ T : ℕ, 0 < T → ∀ g : QT T → ℝ, Measurable g → Bornology.IsBounded (range g) →
        TendstoInDistribution (fun n ω =>
          ((X n ω, originalSheet (M n) (physicalRate (k n)) ω),
           originalIntegral (k n) (M n) (physicalRate (k n)) b γ (u n) (zeroTest g) ω))
          atTop (fun ω => ((Z ω, whiteSheet W ω), hw.noise T (zeroTest g) ω)) Pn P := by
  obtain ⟨hw,ha⟩ := dot_original_limit W M prm hp hk b hg hg' hu hx hv hz law
  exact ⟨hw,fun _ hT g hm hb => ha.integral_on_Q hT g hm hb⟩

end SHEClosed.Actual.PathSpace.Group08
end
