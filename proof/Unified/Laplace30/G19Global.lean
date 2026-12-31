import Unified.DotTakeover.Survival.G19Interval

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Local17.Physical Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

def tile (t : ℝ) (n : ℤ) : Set ℝ :=
  Icc ((n:ℝ)*Real.sqrt t) (((n:ℝ)+1)*Real.sqrt t)

theorem tile_short (t : ℝ) (n : ℤ) : shortWidth (tile t n) t := by
  rintro x ⟨hx,_⟩ y ⟨_,hy⟩
  linarith

theorem tile_cover {t : ℝ} (ht : 0 < t) : (univ : Set ℝ) ⊆ ⋃ n, tile t n := by
  intro y _
  have hp := Real.sqrt_pos.mpr ht
  refine mem_iUnion.mpr ⟨⌊y/Real.sqrt t⌋, ?_⟩
  exact ⟨(le_div_iff₀ hp).mp (Int.floor_le _),
    ((div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)).le⟩

variable {t R C k : ℝ} {N : ℕ}

theorem tile_band (ht : 0 < t) (hn : 4*R+2 ≤ (N:ℝ)) {y : ℝ} {n : ℤ}
    (hy : y ∈ enlarge (tile t n) R t) :
    n ∈ Finset.Icc (⌊y/Real.sqrt t⌋ - (N:ℤ)) (⌊y/Real.sqrt t⌋ + (N:ℤ)) := by
  obtain ⟨z,⟨hz,hz'⟩,w,⟨hw,hw'⟩,rfl⟩ := hy
  have hp := Real.sqrt_pos.mpr ht
  let b := ⌊(z+w)/Real.sqrt t⌋
  have lb : (b:ℝ) ≤ (z+w)/Real.sqrt t := Int.floor_le _
  have ub : (z+w)/Real.sqrt t < (b:ℝ)+1 := Int.lt_floor_add_one _
  have p : (z+w)/Real.sqrt t < (n:ℝ)+1+4*R :=
    (div_lt_iff₀ hp).mpr (by linarith only [hz',hw'])
  have q : (n:ℝ)-4*R < (z+w)/Real.sqrt t :=
    (lt_div_iff₀ hp).mpr (by linarith only [hz,hw])
  apply Finset.mem_Icc.mpr
  change b-(N:ℤ) ≤ n ∧ n ≤ b+(N:ℤ)
  exact_mod_cast (show (b:ℝ)-(N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (b:ℝ)+(N:ℝ) from
    ⟨by linarith only [lb,p,hn],by linarith only [ub,q,hn]⟩)

theorem tile_overlap (ht : 0 < t) (hn : 4*R+2 ≤ (N:ℝ)) (s : Finset ℤ)
    (y : ℝ) (f : ℝ → ℝ) (hf : 0 ≤ f y) :
    (∑ n ∈ s, (enlarge (tile t n) R t).indicator f y) ≤ (2*(N:ℝ)+1)*f y := by
  classical
  let b := ⌊y/Real.sqrt t⌋
  let a := s.filter (fun n => y ∈ enlarge (tile t n) R t)
  have sub : a ⊆ Finset.Icc (b-(N:ℤ)) (b+(N:ℤ)) :=
    fun _ h => tile_band ht hn (Finset.mem_filter.mp h).2
  have card : a.card ≤ 2*N+1 := by
    refine (Finset.card_le_card sub).trans ?_
    rw [Int.card_Icc]
    omega
  simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hf

theorem sum_charges (ht : 0 < t) (hn : 4*R+2 ≤ (N:ℝ)) (s : Finset ℤ) (μ : FM) :
    (∑ n ∈ s, gapPair μ t (enlarge (tile t n) R t)) ≤
      (2*(N:ℝ)+1) * μ.toMeasure.real univ := by
  let A := fun n => enlarge (tile t n) R t
  have ma (n) : MeasurableSet (A n) := isOpen_Ioo.add_left.measurableSet
  let L := 2*(N:ℝ)+1
  have inner (z : ℝ) : (∑ n ∈ s, ∫ y in A n, heatKernel t (z-y)) ≤ L := by
    let f := fun y => heatKernel t (z-y)
    have fi : Integrable f := integrable_heatKernel_sub ht z
    have ii (n : ℤ) (_ : n ∈ s) : Integrable ((A n).indicator f) := fi.indicator (ma n)
    calc
      _ = ∑ n ∈ s, ∫ y, (A n).indicator f y :=
        Finset.sum_congr rfl fun n _ => (integral_indicator (ma n)).symm
      _ = ∫ y, ∑ n ∈ s, (A n).indicator f y :=
        (integral_finsetSum s (f:=fun n => (A n).indicator f) ii).symm
      _ ≤ ∫ y, L * f y := integral_mono
        (integrable_finsetSum s (f:=fun n => (A n).indicator f) ii) (fi.const_mul L)
        (fun y => tile_overlap ht hn s y f (heatKernel_nonneg _ _))
      _ = L := by rw [integral_const_mul]; unfold f; rw [integral_heatKernel_sub ht z,mul_one]
  let g := fun n (z : ℝ) => ∫ y in A n, heatKernel t (z-y)
  have ig (n : ℤ) (_ : n ∈ s) : Integrable (g n) μ.toMeasure := power_heat_integrable μ ht (A n)
  calc
    _ = ∫ z, ∑ n ∈ s, g n z ∂μ.toMeasure := (integral_finsetSum s (f:=g) ig).symm
    _ ≤ ∫ _ : ℝ, L ∂μ.toMeasure :=
      integral_mono (integrable_finsetSum s (f:=g) ig) (integrable_const _) inner
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

theorem global_of_short {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : FM} {X : Paths.Process Ω}
    (h : shortBound P X μ k C R) (hc : 0 < C) (hn : 4*R+2 ≤ (N:ℝ)) (ht : 0 < t) :
    P.real {w | 0 < (X t.toNNReal w).toMeasure univ} ≤
      (C * (2*(N:ℝ)+1)) * t^(-(k+1/2)) * μ.toMeasure.real univ := by
  let E := fun n => {w | 0 < (X t.toNNReal w).toMeasure (tile t n)}
  let U := fun s : Finset ℤ => ⋃ n ∈ s, E n
  have mono : Monotone U := by
    intro s u su w hw
    obtain ⟨n,hn,he⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨n,su hn,he⟩
  have sub : {w | 0 < (X t.toNNReal w).toMeasure univ} ⊆ ⋃ s, U s := by
    intro w hw
    have hp : 0 < (X t.toNNReal w).toMeasure (⋃ n, tile t n) :=
      lt_of_lt_of_le hw (measure_mono (tile_cover ht))
    obtain ⟨n,he⟩ := exists_measure_pos_of_not_measure_iUnion_null hp.ne'
    exact mem_iUnion.mpr ⟨{n}, mem_iUnion₂.mpr ⟨n, Finset.mem_singleton_self n, he⟩⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) mono)
  refine (measureReal_mono sub).trans (le_of_tendsto lim (Eventually.of_forall ?_))
  intro s
  refine (measureReal_biUnion_finset_le (μ:=P) s E).trans ?_
  refine (Finset.sum_le_sum fun n _ => h t ht (tile t n) ordConnected_Icc
    (tile_short t n)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_charges ht hn s μ)
    (show 0 ≤ C * t^(-(k+1/2)) by positivity)).trans_eq ?_
  ring

theorem power_survival {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Law},
        Theory15.BoundaryPower P F μ X u K α γ →
        ∀ t : ℝ, 0 < t →
        P.real {w | 0 < (X t.toNNReal w).toMeasure univ} ≤
          C * t^(-(powerIndex α γ+1/2)) * μ.toMeasure.real univ := by
  obtain ⟨C,R,hc,_,full⟩ := interval_power_survival.{v} ha hg
  obtain ⟨N,hN⟩ := exists_nat_gt (4*R+2)
  refine ⟨C*(2*(N:ℝ)+1),by positivity,?_⟩
  intro Ω m P pr F rc ic μ X u K sol t ht
  exact global_of_short (full sol) hc hN.le ht

end SHEUnified.Group19
end

#check @SHEUnified.Group19.tile
#print axioms SHEUnified.Group19.tile
#check @SHEUnified.Group19.tile_short
#print axioms SHEUnified.Group19.tile_short
#check @SHEUnified.Group19.tile_cover
#print axioms SHEUnified.Group19.tile_cover
#check @SHEUnified.Group19.tile_band
#print axioms SHEUnified.Group19.tile_band
#check @SHEUnified.Group19.tile_overlap
#print axioms SHEUnified.Group19.tile_overlap
#check @SHEUnified.Group19.sum_charges
#print axioms SHEUnified.Group19.sum_charges
#check @SHEUnified.Group19.global_of_short
#print axioms SHEUnified.Group19.global_of_short
#check @SHEUnified.Group19.power_survival
#print axioms SHEUnified.Group19.power_survival
#check @Unified.Theory03.power_heat_integrable
#print axioms Unified.Theory03.power_heat_integrable
#check @MeasureTheory.measureReal_biUnion_finset_le
#print axioms MeasureTheory.measureReal_biUnion_finset_le
