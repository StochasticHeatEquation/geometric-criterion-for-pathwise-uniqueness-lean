import Unified.L15Boundary.Hit

/-! One spectral witness for both return and local dimension, on the entire
parameter range. Original weak equations, all continuous densities and all
open sets. The driver-specific stage approximations are the existing theorems. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

open Unified.Theory14

/-- Only the following parts of the spectral assertion are used.
All fields refer to the same transition family, function and exponent. -/
structure Spectrum (K : Law) (k ρ : ℝ) (Φ : FM → ℝ) : Prop where
  exponent : 0 < ρ ∧ ρ < 1/2
  meas : Measurable Φ
  zero : Φ 0 = 0
  dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν
  holder : ∃ D θ : ℝ, 0 < θ ∧ spectralHolder Φ D θ
  boxes : positiveBoxes Φ
  hits : ∃ C, hitEstimates (unitHit K) C
  eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K k b Φ ν = b^ρ * Φ ν
  wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
    ∃ c : ℝ, unitWeight K k ρ d p c
  drift : ∃ b M : ℝ, 0 < b ∧ b < 1 ∧ (∃ n : ℕ, b = (1/2:ℝ)^n) ∧ 0 < M ∧
    ∀ ν, ¬ hitBox M ν → unitQ K k b (wide 128) ν ≤ b^(3/2:ℝ) * wide 128 ν
  probe : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    c * h^ρ ≤ unitQ K k h observable origin ∧ unitQ K k h observable origin ≤ C * h^ρ

/-- Also recover the uniform version bound from the same spectrum, without
a second independently chosen weight estimate. -/
theorem Spectrum.hit_constants (sp : Spectrum K k ρ Φ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ (∀ ν, unitHit K ν ≤ D * wide 128 ν) ∧
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K k b (wide 128) ν ≤ A * b^ρ * wide 128 ν := by
  obtain ⟨A,hA,hw,_⟩ := SHEUnified.K4.spectral_five_weights sp.wider
  obtain ⟨D,hD,h,_⟩ := sp.hits
  refine ⟨2*A,D,by positivity,hD,h,?_⟩
  intro b hb le ν
  have hv : unitQ K k b (wide 128) ν ≤ A * b^ρ * (wide 128 ν + wide 128 ν) := hw b hb le ν
  exact hv.trans_eq (by ring)

/-- Quantification over densities and open sets is inside the single event. -/
def LocalDimension (P : Measure Ω) (X : Paths.Process Ω) (T D : ℝ) : Prop :=
  ∀ᵐ w ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure z) ∧
    ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal D

set_option maxHeartbeats 1800000 in
theorem local_dimension (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) (sp : Spectrum K (scaling α γ) ρ Φ) :
    LocalDimension P X T (1-2*ρ) := by
  obtain ⟨hr,hu⟩ := sp.exponent
  obtain ⟨D,θ,hθ,reg⟩ := sp.holder
  obtain ⟨C,hit⟩ := sp.hits
  obtain ⟨A,hw⟩ := SHEUnified.K4.spectral_five_weights sp.wider
  obtain ⟨b,M,hb,sb,dy,hm',dr⟩ := sp.drift
  have e : b^(3/2:ℝ) = b * Real.sqrt b := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hb,
      Real.rpow_one, Real.sqrt_eq_rpow]
  simp only [e] at dr
  have eig := sp.eigen (1/2) (by norm_num) (by norm_num)
  rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨a,N,h,rfl,rfl⟩
  · have sol := (Regularity.gaussian_iff hm).mpr h
    have ex := Theory02.WhiteTerminal.existence.{v} h.admissible
    exact whiteDimension (δ := Tight.auxiliaryIndex) sol ex
      (fun _ hh _ => Theory02.WhiteTerminal.half_approximation.{v,0}
        Tight.auxiliaryIndex h.admissible hh)
      (whiteZoomKernel W h.admissible ex) sp.meas sp.dom ht hr hu hit
      hb sb dy hm' sp.boxes hw eig dr hθ reg
  · have sol := (Regularity.stable_iff hm).mpr h
    have ex := Theory01.JumpTerminal.existence.{v} (δ := a) h.admissible
    exact jumpDimension sol ex (fun _ hh _ =>
      Theory01.JumpTerminal.halfApproximation.{v} (δ := a) h.admissible hh)
      (jumpZoomKernel N h.admissible ex) sp.meas sp.dom ht hr hu hit
      hb sb dy hm' sp.boxes hw eig dr hθ reg

def ReturnExponent (α γ ρ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {X : Paths.Process Ω} {u : Paths.Field Ω}, Power P F α γ origin X u →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        let z := ∫ w, returnTest (h ^ (-scaling α γ) *
          HeatStart.evolve (X (1-h).toNNReal w) h 0) ∂P
        c * h^ρ ≤ z ∧ z ≤ C * h^ρ

def BoundaryExponent (α γ ρ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}, μ ≠ 0 →
    Power P F α γ μ X u → ∀ T : ℝ, 0 < T → LocalDimension P X T (1-2*ρ)

/-- Neither the exponent nor the return constants depend on the initial
measure, space, noise or solution. The sole outstanding premise is spectral. -/
theorem dimension_of_spectrum (law : Local17.Physical.actualLaw.{v} K α γ)
    (sp : Spectrum K (scaling α γ) ρ Φ) :
    0 < ρ ∧ ρ < 1/2 ∧ 0 < 1-2*ρ ∧ 1-2*ρ < 1 ∧
    ReturnExponent.{v} α γ ρ ∧ BoundaryExponent.{v} α γ ρ := by
  obtain ⟨hp,hu⟩ := sp.exponent
  refine ⟨hp,hu,by linarith,by linarith,?_,?_⟩
  · obtain ⟨c,C,hc,hC,probe⟩ := sp.probe
    refine ⟨c,C,hc,hC,?_⟩
    intro Ω m P ip F fr fc X u sol h hh le
    dsimp only
    rw [return_read (power_kernel law sol) hh]
    exact probe h hh le
  · intro Ω m P ip F fr fc μ X u hm sol T ht
    exact local_dimension (power_kernel law sol) hm ht sp

/-- No dyadic, support or dimension hypothesis. Both endpoint regimes
are covered by exactly the admissible parameter inequalities. -/
theorem dimension (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (spectral : ∀ K : Law, Local17.Physical.actualLaw.{v} K α γ →
      ∃ ρ Φ, Spectrum K (scaling α γ) ρ Φ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ 0 < 1-2*ρ ∧ 1-2*ρ < 1 ∧
      ReturnExponent.{v} α γ ρ ∧ BoundaryExponent.{v} α γ ρ := by
  obtain ⟨K,law⟩ := law_of_range.{v} ha ha' hg hg'
  obtain ⟨ρ,Φ,sp⟩ := spectral K law
  exact ⟨ρ,dimension_of_spectrum law sp⟩

end SHEUnified.BoundaryFive
