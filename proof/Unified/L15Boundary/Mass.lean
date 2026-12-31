import Unified.L15Boundary.Dimension
import BoundaryLimit

/-! Recover simultaneous local energies of the very same random limit.
The support identification for that limit is the interface to the other group. -/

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
open scoped CompactlySupported

def energy (ν : Measure ℝ) (s a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc a b, ∫⁻ y in Icc a b, (edist x y ^ s)⁻¹ ∂ν ∂ν

/-- Small distances are controlled by the larger exponent. At distances
above one the extra cost is bounded by the squared local mass. -/
theorem energy_compare (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {s t a b l r : ℝ} (hs : 0 < s) (st : s ≤ t) (sub : Icc a b ⊆ Icc l r)
    (h : energy ν t l r < ∞) : energy ν s a b < ∞ := by
  have bd (d : ℝ≥0∞) : (d^s)⁻¹ ≤ 1 + (d^t)⁻¹ := by
    rw [← ENNReal.rpow_neg,← ENNReal.rpow_neg]
    rcases le_total d 1 with hd | hd
    · exact (ENNReal.rpow_le_rpow_of_exponent_ge hd (neg_le_neg st)).trans
        (le_add_of_nonneg_left bot_le)
    · exact (ENNReal.rpow_le_one_of_one_le_of_neg hd (neg_lt_zero.mpr hs)).trans
        (le_add_of_nonneg_right bot_le)
  let L := ν.restrict (Icc l r)
  have finite : L univ < ∞ := by
    unfold L
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  have cmp : energy ν s a b ≤
      ∫⁻ x, (L univ + ∫⁻ y, (edist x y ^ t)⁻¹ ∂L) ∂L := by
    apply lintegral_mono' (Measure.restrict_mono sub le_rfl)
    intro x
    calc
      _ ≤ ∫⁻ y, (1 + (edist x y ^ t)⁻¹) ∂L :=
        lintegral_mono' (Measure.restrict_mono sub le_rfl) (fun y => bd (edist x y))
      _ = _ := by rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
  refine cmp.trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top finite finite,h⟩

/-- A single null set works for all real subcritical s and all intervals. -/
theorem simultaneous_energy {B : Ω → Measure ℝ}
    (hu : ρ < 1/2) (fin : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w))
    (fixed : ∀ s : ℝ, 0 < s → s < 1-2*ρ → ∀ a b : ℝ,
      ∀ᵐ w ∂P, energy (B w) s a b < ∞) :
    ∀ᵐ w ∂P, ∀ s : ℝ, 0 < s → s < 1-2*ρ → ∀ a b : ℝ, energy (B w) s a b < ∞ := by
  obtain ⟨t,_,ht,lim⟩ := exists_seq_strictMono_tendsto' (show 0 < 1-2*ρ by linarith)
  filter_upwards [fin,ae_all_iff.mpr fun n => ae_all_iff.mpr fun m : ℕ =>
    fixed (t n) (ht n).1 (ht n).2 (-m) m] with w hw h s hs lt a b
  haveI : IsLocallyFiniteMeasure (B w) := hw
  obtain ⟨n,hn⟩ := (lim.eventually (lt_mem_nhds lt)).exists
  obtain ⟨m,hm⟩ := exists_nat_gt (max (-a) b)
  have sub : Icc a b ⊆ Icc (-(m:ℝ)) m :=
    Icc_subset_Icc (by linarith [le_max_left (-a) b]) (by linarith [le_max_right (-a) b])
  exact energy_compare (B w) hs (le_of_lt hn) sub (h n m)

def FullVague (P : Measure Ω) (Φ : FM → ℝ) (X : Paths.Process Ω)
    (k ρ T : ℝ) (B : Ω → Measure ℝ) : Prop :=
  ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧ realVague (fun n : ℕ => volume.withDensity
    (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)

theorem full_vague_of_limit {B : Ω → Measure ℝ} {ht : 0 < T}
    (lim : boundaryLimit P F Φ X k ρ ht B) : FullVague P Φ X k ρ T B := by
  filter_upwards [lim.2.2] with w hw
  refine ⟨lim.2.1 w,fun g => ?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  have eq (n : ℕ) : T * (1/2:ℝ)^(n+1) = halfScale T n := by
    rw [div_pow,one_pow,← div_eq_mul_one_div]
    rfl
  simp_rw [eq]
  exact hw.1 g

set_option maxHeartbeats 1250000 in
/-- A version of the dyadic limit need only be given on a full event.
No support or hit premise enters the energy proof. -/
theorem energy_of_vague {B : Ω → Measure ℝ}
    (path : Paths.PathData P F α μ X u) (ht : 0 < T) (hp : 0 < ρ) (hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (two : twoCentreInput P Φ X k ρ T) (lim : FullVague P Φ X k ρ T B) :
    ∀ᵐ w ∂P, ∀ s : ℝ, 0 < s → s < 1-2*ρ → ∀ a b : ℝ, energy (B w) s a b < ∞ := by
  let Y := boundarySequence Φ X k ρ T
  have md (n) : Measurable (fun p : Ω × ℝ => Y n p.1 p.2) :=
    densityMeas path mf _ _ _ _
  have moment : ∀ l r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
      (∫⁻ w, Y n w x * Y n w y ∂P) ≤ ENNReal.ofReal
        (A * (min (max (halfScale T n) (|x-y|^2)) 1) ^ (-ρ)) := by
    intro l r
    obtain ⟨A,ha,h⟩ := two l r
    exact ⟨A,ha,fun n => h _ (halfScaleRange ht n).1 (halfScaleRange ht n).2⟩
  have tail : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (Y n w))) ∧
      vagueOn (fun n => volume.withDensity (Y n w)) (B w) := by
    filter_upwards [lim] with w hw
    haveI : IsLocallyFiniteMeasure (B w) := hw.1
    have fin (n : ℕ) : IsLocallyFiniteMeasure (volume.withDensity (Y n w)) :=
      dyadicFinite dom ht X k ρ w n
    refine ⟨hw.1,fin,vagueOfReal fin (fun g => ?_)⟩
    have eq (n : ℕ) : halfScale T n = T * (1/2:ℝ)^(n+1) := by
      rw [div_pow,one_pow,← div_eq_mul_one_div]
      rfl
    unfold Y boundarySequence
    simp_rw [eq]
    exact (hw.2 g).comp (tendsto_add_atTop_nat 1)
  exact simultaneous_energy hu (lim.mono fun _ h => h.1)
    (fun s _ h => finiteEnergy hp h md tail moment)

def BoundaryMass (P : Measure Ω) (Φ : FM → ℝ) (X : Paths.Process Ω)
    (k ρ T : ℝ) (B : Ω → Measure ℝ) : Prop :=
  Measurable B ∧ FullVague P Φ X k ρ T B ∧
  ∀ᵐ w ∂P, (∀ s : ℝ, 0 < s → s < 1-2*ρ → ∀ a b : ℝ, energy (B w) s a b < ∞) ∧
    (B w).support = canonicalBoundary X T w ∧
    ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure z →
      (B w).support = frontier {y | (z y : ℝ) = 0}

set_option maxHeartbeats 1600000 in
theorem boundary_mass_of_limit {B : Ω → Measure ℝ}
    (sol : BoundarySolution P F K α γ μ X u) (hm : μ ≠ 0) (ht : 0 < T)
    (sp : Spectrum K (scaling α γ) ρ Φ)
    (mb : Measurable B) (lim : FullVague P Φ X (scaling α γ) ρ T B)
    (ident : ∀ᵐ w ∂P, (B w).support = canonicalBoundary X T w) :
    BoundaryMass P Φ X (scaling α γ) ρ T B := by
  obtain ⟨D,θ,hθ,reg⟩ := sp.holder
  have two : twoCentreInput P Φ X (scaling α γ) ρ T :=
    SHEUnified.K4.two_center_moment sol ht sp.exponent.1 sp.exponent.2 sp.meas sp.zero
      sp.dom hθ reg sp.wider sp.eigen
  have path := (sol.data hm ht).1.1
  have en := energy_of_vague path ht sp.exponent.1 sp.exponent.2 sp.meas sp.dom two lim
  refine ⟨mb,lim,?_⟩
  filter_upwards [en,ident] with w hw id
  refine ⟨hw,id,fun z hz he => ?_⟩
  have e : z = ⇑(Shift.recoveredProfile (X T.toNNReal w)) :=
    Paths.density_unique hz (Shift.recoveredProfile _).continuous
      (he.symm.trans (Shift.recover_spec ⟨z,hz,he⟩))
  rw [e]
  exact id

set_option maxHeartbeats 1400000 in
/-- Use the existing martingale-limit theorem. The other group's support
statement can be specialized to this B, with no moment or energy input. -/
theorem boundary_mass (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) (sp : Spectrum K (scaling α γ) ρ Φ)
    (support : ∀ B : Ω → Measure ℝ, Measurable B → FullVague P Φ X (scaling α γ) ρ T B →
      ∀ᵐ w ∂P, (B w).support = canonicalBoundary X T w) :
    ∃ B : Ω → Measure ℝ, BoundaryMass P Φ X (scaling α γ) ρ T B := by
  obtain ⟨hx,scale,_⟩ := sol.data hm ht
  have mass : massInput P μ X := by
    rcases sol with ⟨W,h,_,_⟩ | ⟨a,N,h,_,_⟩
    · exact (gaussianMassVariation h).1
    · exact (stableMassVariation h).1
  have half := halfFromEigen hx.1.adapted hx.1.initial hx.2.2.2 hx.2.2.1 scale
    sp.meas sp.dom (sp.eigen (1/2) (by norm_num) (by norm_num)) T
  obtain ⟨B,lim⟩ := boundaryOfMass hx.1 sp.meas sp.dom ht mass half
  have mb : Measurable B := lim.1.mono (iSup_le (dyadicInfo F ht).le) le_rfl
  have full := full_vague_of_limit lim
  exact ⟨B,boundary_mass_of_limit sol hm ht sp mb full (support B mb full)⟩

end SHEUnified.BoundaryFive
