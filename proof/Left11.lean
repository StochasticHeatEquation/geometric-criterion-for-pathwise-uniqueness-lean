import Generator11
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]
def BadMark (T : ℝ) (ν : ℝ → Measure ℝ) (a : ℝ → ℝ → ℝ)
    (atom : ℝ → ℝ → ℝ → Prop) (i : ℕ) :=
  ∃ s ∈ Ioc 0 T, ∃ y z : ℝ, |y| ≤ (i:ℝ)+1 ∧ 1/((i:ℝ)+1) ≤ z ∧ z ≤ (i:ℝ)+1 ∧
    atom s y z ∧ ν s = 0 ∧ a s y ≠ 0

theorem band_exhaust {y z : ℝ} (hz : 0 < z) :
    ∃ i : ℕ, |y| ≤ (i:ℝ)+1 ∧ 1/((i:ℝ)+1) ≤ z ∧ z ≤ (i:ℝ)+1 := by
  obtain ⟨i,hi⟩ := exists_nat_gt (max |y| (max z (1/z)))
  obtain ⟨hy,hz',hu⟩ := (max_lt_iff.mp hi).imp_right max_lt_iff.mp
  refine ⟨i,by linarith,?_,by linarith⟩
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [(div_lt_iff₀ hz).mp hu]

def LeftSafe (T : ℝ) (X ν : ℝ → Measure ℝ) :=
  ∀ s ∈ Ioc 0 T, ν s = 0 → X s = 0

theorem gaussian_left {T : ℝ} {X ν : ℝ → Measure ℝ}
    (mass : ∀ s ∈ Ioc 0 T, X s univ = ν s univ) : LeftSafe T X ν := by
  intro s hs h
  apply Measure.measure_univ_eq_zero.mp
  rw [mass s hs,h]
  simp

theorem stable_left {T : ℝ} (μ : Measure Ω)
    (X ν : Ω → ℝ → Measure ℝ) (a : Ω → ℝ → ℝ → ℝ)
    (atom : Ω → ℝ → ℝ → ℝ → Prop) (count : ℕ → Ω → ℝ≥0∞)
    (hm : ∀ i, Measurable (count i))
    (zero : ∀ i, (∫⁻ o, count i o ∂μ) = 0)
    (detect : ∀ᵐ o ∂μ, ∀ i, BadMark T (ν o) (a o) (atom o) i → 0 < count i o)
    (jump : ∀ᵐ o ∂μ, ∀ s ∈ Ioc 0 T, X o s univ ≠ ν o s univ →
      ∃ y z : ℝ, 0 < z ∧ atom o s y z ∧ a o s y ≠ 0) :
    ∀ᵐ o ∂μ, LeftSafe T (X o) (ν o) := by
  have h0 : ∀ᵐ o ∂μ, ∀ i, count i o = 0 :=
    ae_all_iff.mpr (fun i => (lintegral_eq_zero_iff (hm i)).mp (zero i))
  filter_upwards [h0,detect,jump] with o ho hd hj
  intro s hs he
  apply Measure.measure_univ_eq_zero.mp
  by_contra ne
  have hm' : X o s univ ≠ ν o s univ := by simpa [he] using ne
  obtain ⟨y,z,hz,haz,ha⟩ := hj s hs hm'
  obtain ⟨i,hy,lo,hi⟩ := band_exhaust (y := y) hz
  exact (hd i ⟨s,hs,y,z,hy,lo,hi,haz,he,ha⟩).ne' (ho i)

theorem live_prefix {T : ℝ} {X ν : ℝ → Measure ℝ}
    (safe : LeftSafe T X ν)
    (absorb : ∀ r ∈ Icc 0 T, X r = 0 → ∀ t ∈ Icc r T, X t = 0)
    {v : ℝ} (hv : v ∈ Icc 0 T) (h : X v ≠ 0) :
    (∀ r ∈ Icc 0 v, X r ≠ 0) ∧ (∀ r ∈ Ioc 0 v, ν r ≠ 0) := by
  have p : ∀ r ∈ Icc 0 v, X r ≠ 0 :=
    fun r hr hz => h (absorb r ⟨hr.1,hr.2.trans hv.2⟩ hz v ⟨hr.2,hv.2⟩)
  exact ⟨p,fun r hr hz => p r ⟨hr.1.le,hr.2⟩ (safe r ⟨hr.1,hr.2.trans hv.2⟩ hz)⟩
#print axioms gaussian_left
#print axioms stable_left
#print axioms live_prefix
end Gen.Par
