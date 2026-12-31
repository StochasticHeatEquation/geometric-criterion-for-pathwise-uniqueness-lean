import FarScalar
import SheTheorem.WalshStoppedEnergy
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

open SheTheorem Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous]

def cut (A : ℝ≥0 → Ω → ℝ≥0∞) (v : ℝ≥0) (n : ℕ) (z : Ω) : ℝ≥0 :=
  sInf (insert v {r | r ≤ v ∧ (n:ℝ≥0∞) ≤ A r z})

theorem cut_reaches {A : ℝ≥0 → Ω → ℝ≥0∞} {v : ℝ≥0} {z : Ω}
    (hm : Monotone fun t => A t z) (hf : A v z < ∞) :
    ∃ n : ℕ, 0 < n ∧ cut A v n z = v := by
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hf.ne
  have hp : 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  refine ⟨n,hp,?_⟩
  have he : {r | r ≤ v ∧ (n:ℝ≥0∞) ≤ A r z} = ∅ := by
    ext r
    simp only [mem_ofPred_eq,notMem_empty,iff_false]
    exact fun ⟨a,b⟩ => hn.not_ge (b.trans (hm a))
  simp [cut,he]

def clk (α : Index) (g : Ω → ℝ≥0 → ℝ → ℝ) (t : ℝ≥0) (z : Ω) :=
  ∫⁻ s in Ioc 0 t, ∫⁻ y, ‖g z s y‖ₑ ^ α.val ∂volume ∂ds

def mark (g : Ω → ℝ≥0 → ℝ → ℝ) (p : Ω × Point) :=
  g p.1 p.2.1 p.2.2.1 * max p.2.2.2 0

variable (e : Label P F q H a K C c h)

def StoppedStable {α : Index} (D : MarkedPRM α P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : Ω → ℝ≥0 → ℝ → ℝ),
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2) ∧
    (∀ z y, g z 0 y = 0) ∧
    (∀ᵐ z ∂P.prod (ds.prod (volume : Measure ℝ)),
      z.2.1 ∈ Ioc e.t v → z.2.2 ∉ e.J z.2.1 → g z.1 z.2.1 z.2.2 = 0) ∧
    (∀ T, ∀ᵐ z ∂P, clk α g T z < ∞) ∧
    ∀ n : ℕ, 0 < n → ∃ J : ℝ≥0 → Ω → ℝ,
      Unified.Stable.IsIntegral D (fun z p =>
        stopped (fun w => ↑(cut (clk α g) v n w)) (mark g) (z,p)) J ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, r ≤ cut (clk α g) v n z →
        e.X v r z = e.X v e.t z + (J r z - J e.t z)

set_option maxHeartbeats 800000 in
theorem stable_of_stops {α : Index} {D : MarkedPRM α P F} (hd : StoppedStable e D) :
    Stable e D := by
  intro v hv
  obtain ⟨g,hp,h0,hs,hc,he⟩ := hd v hv
  have pred := predictable_lift (F:=F) (H:=g) hp
  obtain ⟨I,hi,_⟩ := (D.amplitude_iff g pred).mpr hc
  refine ⟨mark g,I,hi,?_,?_⟩
  · filter_upwards [lift_null α hs] with z hz
    intro ht hy
    unfold mark
    rw [hz ht hy,zero_mul]
  have hz : ∀ z (p : Point), p.1 = 0 → mark g (z,p) = 0 := by
    intro z p ht
    simp [mark,ht,h0]
  have hall (n : ℕ) : ∀ᵐ z ∂P, 0 < n → cut (clk α g) v n z = v →
      ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + (I r z - I e.t z) := by
    by_cases hn : 0 < n
    · obtain ⟨J,hj,hb⟩ := he n hn
      have eq := (stop_integral (f:=mark g) pred hi.isIntegral hz (cut (clk α g) v n)).unique hj
      filter_upwards [eq,hb] with z eqz hzb
      intro _ hvz r hr
      have hrr : r ≤ cut (clk α g) v n z := hr.2.trans_eq hvz.symm
      rw [hzb r hr hrr, ← eqz r, ← eqz e.t]
      simp only [stoppedProcess, hvz, min_eq_left (WithTop.coe_le_coe.mpr hr.2),
        min_eq_left (WithTop.coe_le_coe.mpr hv.1)]
      rfl
    · exact .of_forall fun z h => (hn h).elim
  filter_upwards [ae_all_iff.mpr hall,hc v] with z hh hf
  have hm : Monotone fun t => clk α g t z := fun _ _ h => lintegral_mono_set (Ioc_subset_Ioc_right h)
  obtain ⟨n,hn,heq⟩ := cut_reaches hm hf
  exact hh n hn heq

#print axioms stable_of_stops
end FarPair
#check SheTheorem.stopped_localIntegral_ae
#check SheTheorem.continuous_stopped_path
