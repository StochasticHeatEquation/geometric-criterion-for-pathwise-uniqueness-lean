import SchemePhysical
import Unified.Theory11.ExternalMarkRaw14
import Unified.Theory11.AtomicHilbertDriver14
import CellCloud20
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray

open SHEUnified.G20Desc
open Unified.Theory14.Source
open SHEG14.Selected (Law Windows real_law)

/-- Fixed reference index used only for a proof of the finite estimate. -/
def planeIndex : Index := ⟨3/2,by constructor <;> norm_num⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q : ℕ} {γ : ℝ}
    {N : Ω → Measure Point} {c : Windows q → Ω → ℕ}
    {v : Paths.Field Ω} {Z : Ω → Space}

/-- Work on the original product sigma field for all three readouts.
Only a subsequent estimate needs completion. -/
theorem physical_coupling (hq : 0 < q) (raw : Law q P F N c) :
    ∃ (R : Measure (Ω × Cloud)) (_hR : IsProbabilityMeasure R)
      (D : MarkedPRM planeIndex R (together F rainHistory)),
      (∀ E : Set Ω, R (Prod.fst ⁻¹' E) = P E) ∧
      (∀ᵐ z ∂R, N z.1 = select (atomic planeIndex hq) (D.N z)) ∧
      ∀ t, Measurable[together F rainHistory t,F t] Prod.fst := by
  have : StandardBorelSpace Cloud := cloud_standard
  let B := rainPRM planeIndex
  have ref := real_law B hq
  obtain ⟨R,hR,D,he,ho,hc⟩ := SHEG14.Marking.couple (μ:=SHEG14.Selected.rate q) (N:=N) (M:=SHEG14.Selected.noise B hq)
    (F:=F) (c:=c) (d:=SHEG14.Selected.count B hq) B raw.meas ref.meas raw.version ref.version
    (fun A => (raw.poisson A).trans (ref.poisson A).symm) raw.disjoint ref.disjoint
    raw.past ref.past raw.independent
  refine ⟨R,hR,D,ho,?_,fun t => @measurable_fst Ω Cloud (F t) (rainHistory t)⟩
  filter_upwards [hc] with z hz
  rw [he]
  exact hz

/-- Completion only changes the auxiliary sigma fields. All probabilities,
the observations and the predictable field downstairs stay as supplied. -/
theorem control_of_physical_law (hq : 0 < q) (raw : Law q P F N c)
    (b : Scheme 2) (h : Admissible 2 γ)
    (hp : Paths.PredictableField F.predictable v) (hz : represents P read Z v) :
    AtomicControl P q N b γ Z v := by
  obtain ⟨R,hR,D,d,e,f⟩ := physical_coupling hq raw
  have hc := usual_complete (together F rainHistory) R
  have hr : (usual (together F rainHistory) R).IsRightContinuous := inferInstance
  refine control_of_projection (mU := ambient R) (π := Prod.fst)
    (G := usual (together F rainHistory) R) (R := completedLaw R)
    (N:=N) (usualPRM D) hq d ?_ ?_ b h hp hz
  · exact fun t => (f t).mono (original_le (together F rainHistory) R t) le_rfl
  · exact e

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [F.IsComplete P] [F.IsRightContinuous]
    {k : ℕ → ℕ} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}

/-- V8 Gaussian case. N is the original finite PRM at rate 2*k^2 with marks
1/k. The X n and u n are the given density classes and representatives.
All random variables in the conclusion are on the original spaces. -/
theorem gaussian_physical (W : WhiteNoise P F)
    (M : ∀ n, Ωn n → Measure Point) (μ : FiniteMeasure ℝ)
    {cnt : ∀ n, Windows (k n) → Ωn n → ℕ}
    (raw : ∀ n, Law (k n) (Pn n) (Fn n) (M n) (cnt n))
    (hk2 : ∀ n, 2 ≤ k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (M n) (physicalRate (k n)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (X n ω,physicalSheet (M n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P X Z (fun n => physicalSheet (M n) (physicalRate (k n))) (whiteSheet W)
        (fun n => physicalIntegral (k n) (M n) (physicalRate (k n)) b γ (u n)) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  exact gaussian_of_control W M μ hk b h hu hx eq
    (fun n => control_of_physical_law (lt_of_lt_of_le (by decide : (0:ℕ) < 2) (hk2 n))
      (raw n) b h (hu n) (hx n)) hv hz law

theorem gaussian_v8 (W : WhiteNoise P F)
    (M : ∀ n, Ωn n → Measure Point) (μ : FiniteMeasure ℝ)
    {cnt : ∀ n, Windows (k n) → Ωn n → ℕ}
    (raw : ∀ n, Law (k n) (Pn n) (Fn n) (M n) (cnt n))
    (hk2 : ∀ n, 2 ≤ k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : ∀ n, OriginalWeak (Pn n) μ (k n) (M n) (physicalRate (k n)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (X n ω,originalSheet (M n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P X Z (fun n => originalSheet (M n) (physicalRate (k n))) (whiteSheet W)
        (fun n => originalIntegral (k n) (M n) (physicalRate (k n)) b γ (u n)) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  have hn (n) : (∀ᵐ ω ∂Pn n, originalMarks (M n ω)) ∧ originalMarks (physicalRate (k n)) := by
    obtain ⟨R,hR,D,d,e,_⟩ := physical_coupling
      (lt_of_lt_of_le (by decide : (0:ℕ) < 2) (hk2 n)) (raw n)
    exact projection_marks (π := Prod.fst) (R:=R) (N:=M n) D (lt_of_lt_of_le (by decide : (0:ℕ) < 2) (hk2 n)) d e
  have he (n) := (hn n).1.mono fun ω hω =>
    original_agrees (k n) (M n) (physicalRate (k n)) b γ (u n) ω hω (hn n).2
  have hs (n) : originalSheet (M n) (physicalRate (k n)) =ᵐ[Pn n]
      physicalSheet (M n) (physicalRate (k n)) := (he n).mono fun _ e => e.1
  obtain ⟨hw,hL,hR⟩ := gaussian_physical W M μ raw hk2 hk b hg hg' hu hx
    (fun n => (eq n).stage (hn n).1 (hn n).2) hv hz
    (pair_law_congr law hs EventuallyEq.rfl)
  refine ⟨hw,?_,hR⟩
  intro T hT g hg0 ht
  refine (hL T hT g hg0 ht).congr (fun n => ?_) EventuallyEq.rfl
  filter_upwards [he n] with ω hω
  exact Prod.ext (Prod.ext rfl hω.1.symm) (hω.2 g).symm


/-- Retain any prelimit and limiting versions of the rational data.
Each equality is needed separately almost surely for each rectangle. -/
theorem gaussian_version_v8 (W : WhiteNoise P F)
    (M : ∀ n, Ωn n → Measure Point) (μ : FiniteMeasure ℝ)
    {cnt : ∀ n, Windows (k n) → Ωn n → ℕ}
    (raw : ∀ n, Law (k n) (Pn n) (Fn n) (M n) (cnt n))
    (hk2 : ∀ n, 2 ≤ k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : ∀ n, OriginalWeak (Pn n) μ (k n) (M n) (physicalRate (k n)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    {Dn : ∀ n, Ωn n → Sheets} {A : Ω → Sheets}
    (hd : ∀ n i, ∀ᵐ ω ∂Pn n, Dn n ω i = originalSheet (M n) (physicalRate (k n)) ω i)
    (ha : ∀ i, ∀ᵐ ω ∂P, A ω i = whiteSheet W ω i)
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P X Z Dn A
        (fun n => originalIntegral (k n) (M n) (physicalRate (k n)) b γ (u n)) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  have e (n) : Dn n =ᵐ[Pn n] originalSheet (M n) (physicalRate (k n)) :=
    (ae_all_iff.mpr (hd n)).mono fun _ h => funext h
  have e' : A =ᵐ[P] whiteSheet W := (ae_all_iff.mpr ha).mono fun _ h => funext h
  obtain ⟨hw,hL,hR⟩ := gaussian_v8 W M μ raw hk2 hk b hg hg' hu hx eq hv hz
    (pair_law_congr law e e')
  exact ⟨hw,hL.congr_arrays (fun n => (e n).symm) e'.symm,hR⟩

end SHEClosed.Actual.PathSpace.Group08
#print axioms SHEClosed.Actual.PathSpace.Group08.control_of_physical_law
#print axioms SHEClosed.Actual.PathSpace.Group08.gaussian_physical

#print axioms SHEClosed.Actual.PathSpace.Group08.gaussian_v8

#print axioms SHEClosed.Actual.PathSpace.Group08.gaussian_version_v8

#print axioms SHEClosed.Actual.PathSpace.Group08.physical_coupling
