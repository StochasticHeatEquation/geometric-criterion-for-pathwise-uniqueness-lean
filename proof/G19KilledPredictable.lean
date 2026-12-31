import G19KilledEvent
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Killed
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C : Set Ω} {Θ : Ω → Ω}

abbrev Field (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ
abbrev Plane := ℝ × ℝ

def strip (t T : ℝ≥0) : Measure Plane :=
  (volume.restrict (Ioc (t:ℝ) (T:ℝ))).prod volume

instance strip_sfinite (t T : ℝ≥0) : SFinite (strip t T) := by
  unfold strip
  infer_instance

def read (u : Field Ω) (w : Ω) (p : Plane) : ℝ :=
  u p.1.toNNReal w p.2

def pred (F : Filtration ℝ≥0 m) (u : Field Ω) : Prop :=
  Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2)

def good (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0) (u : Field Ω) : Prop :=
  pred F u ∧ ∀ᵐ w ∂P, MemLp (read u w) 2 (strip t T)

def causal (F : Filtration ℝ≥0 m) (C : Set Ω) (Θ : Ω → Ω) (t T : ℝ≥0) : Prop :=
  ∀ r ∈ Icc t T, ∀ A : Set Ω, MeasurableSet[F r] A → MeasurableSet[F r] (C ∩ Θ ⁻¹' A)

theorem causal_id (hc : MeasurableSet[F t] C) : causal F C id t T :=
  fun _ hr _ ha => (F.mono hr.1 _ hc).inter ha

open Classical in
def reindex (t T : ℝ≥0) (C : Set Ω) (Θ : Ω → Ω) (p : ℝ≥0 × Ω) :=
  (p.1, if p ∈ Ioc t T ×ˢ C then Θ p.2 else p.2)

/-- On the open-left window the map changes only the outcome. For a
generator based before t the relevant information is already in F t. -/
theorem reindex_measurable (hc : MeasurableSet[F t] C) (ha : causal F C Θ t T) :
    @Measurable _ _ F.predictable F.predictable (reindex t T C Θ) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply measurable_generateFrom
  rintro _ (⟨A,hA,rfl⟩ | ⟨r,A,hA,rfl⟩)
  · have e : reindex t T C Θ ⁻¹' ({⊥} ×ˢ A) = ({⊥} ×ˢ A) := by
      ext ⟨s,w⟩
      by_cases hs : s = ⊥
      · subst s
        simp [reindex]
      have nz : s ≠ 0 := hs
      simp [reindex,nz]
    rw [e]
    exact measurableSet_predictable_singleton_bot_prod hA
  by_cases h : max r t ≤ T
  · have hpre := ha (max r t) ⟨le_max_right _ _,h⟩ A (F.mono (le_max_left _ _) _ hA)
    have e : reindex t T C Θ ⁻¹' (Ioi r ×ˢ A) =
        ((Ioi r ×ˢ A) \ (Ioc t T ×ˢ C)) ∪ (Ioc (max r t) T ×ˢ (C ∩ Θ ⁻¹' A)) := by
      ext ⟨s,w⟩
      simp only [mem_preimage,reindex,mem_prod,Set.mem_sdiff,mem_union,mem_Ioi,mem_Ioc,mem_inter_iff,
        max_lt_iff]
      split <;> grind
    rw [e]
    exact ((measurableSet_predictable_Ioi_prod hA).diff
      (measurableSet_predictable_Ioc_prod t T hc)).union
      (measurableSet_predictable_Ioc_prod _ _ hpre)
  have e : reindex t T C Θ ⁻¹' (Ioi r ×ˢ A) = Ioi r ×ˢ A := by
    ext ⟨s,w⟩
    simp only [mem_preimage,reindex,mem_prod,mem_Ioi,mem_Ioc]
    have empty : r < s → t < s → s ≤ T → False :=
      fun a b c => h ((max_lt a b).le.trans c)
    split <;> grind
  rw [e]
  exact measurableSet_predictable_Ioi_prod hA

def star (t T : ℝ≥0) (C : Set Ω) (Θ : Ω → Ω) (u : Field Ω) : Field Ω :=
  fun s w y => (Ioc t T ×ˢ C).indicator (fun p => u p.1 (Θ p.2) y) (s,w)

theorem star_pred (hc : MeasurableSet[F t] C) (ha : causal F C Θ t T)
    {u : Field Ω} (hu : pred F u) : pred F (star t T C Θ u) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let B : Set ((ℝ≥0 × Ω) × ℝ) := Prod.fst ⁻¹' (Ioc t T ×ˢ C)
  have mb : MeasurableSet B := measurable_fst (measurableSet_predictable_Ioc_prod t T hc)
  have mu : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  let φ : (ℝ≥0 × Ω) × ℝ → (ℝ≥0 × Ω) × ℝ :=
    fun p => (reindex t T C Θ p.1,p.2)
  have mφ : Measurable φ :=
    ((reindex_measurable hc ha).comp measurable_fst).prodMk measurable_snd
  have e : (fun p : (ℝ≥0 × Ω) × ℝ => star t T C Θ u p.1.1 p.1.2 p.2) =
      B.indicator (fun p => u (φ p).1.1 (φ p).1.2 (φ p).2) := by
    funext p
    by_cases hp : p.1 ∈ Ioc t T ×ˢ C
    · rw [indicator_of_mem (show p ∈ B from hp)]
      simp only [star,indicator_of_mem hp,φ,reindex,if_pos hp]
    rw [indicator_of_notMem (show p ∉ B from hp)]
    exact indicator_of_notMem hp _
  unfold pred
  rw [e]
  exact (mu.comp mφ).indicator mb

theorem strip_mem (t T : ℝ≥0) : ∀ᵐ p ∂strip t T, p.1.toNNReal ∈ Ioc t T := by
  unfold strip
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  exact ⟨Real.lt_toNNReal_iff_coe_lt.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩

theorem read_star (u : Field Ω) (w : Ω) :
    read (star t T C Θ u) w =ᵐ[strip t T] C.indicator (fun v => read u (Θ v)) w := by
  filter_upwards [strip_mem t T] with p hp
  by_cases hw : w ∈ C
  · have hm : (p.1.toNNReal,w) ∈ Ioc t T ×ˢ C := ⟨hp,hw⟩
    simp only [read,star,indicator_of_mem hw,indicator_of_mem hm]
  have hm : (p.1.toNNReal,w) ∉ Ioc t T ×ˢ C := fun h => hw h.2
  simp only [read,star,indicator_of_notMem hw,indicator_of_notMem hm,Pi.zero_apply]

theorem star_good (tr : Transport P C Θ) (hc : MeasurableSet[F t] C)
    (ha : causal F C Θ t T) {u : Field Ω} (hu : good P F t T u) :
    good P F t T (star t T C Θ u) := by
  refine ⟨star_pred hc ha hu.1,?_⟩
  have h := tr.pull (p := fun w => MemLp (read u w) 2 (strip t T)) hu.2
  filter_upwards [(ae_restrict_iff' (F.le t _ hc)).mp h] with w hw
  have e := read_star (t := t) (T := T) (C := C) (Θ := Θ) u w
  by_cases a : w ∈ C
  · rw [indicator_of_mem a] at e
    exact MemLp.ae_eq e.symm (hw a)
  rw [indicator_of_notMem a] at e
  exact MemLp.ae_eq e.symm MemLp.zero

end SHEUnified.Group19.Killed
end

#check @SHEUnified.Group19.Killed.reindex_measurable
#print axioms SHEUnified.Group19.Killed.reindex_measurable
#check @SHEUnified.Group19.Killed.star_pred
#print axioms SHEUnified.Group19.Killed.star_pred
#check @SHEUnified.Group19.Killed.read_star
#print axioms SHEUnified.Group19.Killed.read_star
#check @SHEUnified.Group19.Killed.star_good
#print axioms SHEUnified.Group19.Killed.star_good
