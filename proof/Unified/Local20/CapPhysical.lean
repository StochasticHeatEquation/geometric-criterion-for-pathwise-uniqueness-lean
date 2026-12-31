import Unified.Local20.CapDensity

/-! Compare on the actual nonnegative time axis, with the spatial
restriction and the zero-time convention of the finite-cap driver. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

def box (S : ℝ≥0) (U : Set ℝ) :=
  (((volume : Measure ℝ).comap NNReal.toReal).prod (volume : Measure ℝ)).restrict
    (Ioc 0 S ×ˢ U)

def embed : ℝ≥0 × ℝ → Plane := Prod.map NNReal.toReal id

theorem embedding : MeasurableEmbedding embed :=
  (NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)).prodMap .id

theorem map_box (S : ℝ≥0) : (box S univ).map embed = Clock.spaceTime S := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) S = Ioc 0 S := by ext s; simp
  rw [box,← Measure.prod_restrict,Measure.restrict_univ,embed,
    ← Measure.map_prod_map _ _ he.measurable measurable_id,Measure.map_id,
    ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
    he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (0:ℝ) S ⊆ Ici 0 from fun _ hx => hx.1.le)]
  rfl

theorem box_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℝ≥0) (f : Plane → E) :
    (∫ z, f (embed z) ∂box S univ) = ∫ z, f z ∂Clock.spaceTime S := by
  rw [← map_box,embedding.integral_map]

def active (U : Set ℝ) (k : Cut) : Set Point := Prod.snd ⁻¹' (U ×ˢ Ioc k.lo k.hi)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : Cut}
    {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {U : Set ℝ} {b : Ω → Field} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Conv.Space}

def drive (b : Ω → Field) (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (x : ℝ) :
    Conv.Space :=
  if 0 < s then (b ω (s,x) * H s ω x) • Conv.atom 1 s x else 0

def drift (a : Index) (U : Set ℝ) (M : ℝ) (b : Ω → Field) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) :=
  (∫ z in Ioi M, z ∂marks a) • ∫ p, drive b H p.1 ω p.2 ∂box 1 U

omit [F.IsComplete P] [F.IsRightContinuous] [Countable κ] in
theorem active_jump (hs : ∀ (s : ℝ≥0) ω y, y ∉ U → b ω (s,y) = 0)
    (j : Tail.Jump d D (drive b H) 0 1 (active U k) Z) :
    Tail.Jump d D (rawDriver (linearInput b (view H))) 0 1 (band k) Z := by
  refine ⟨j.1,j.2.1,fun i => ?_⟩
  have he : markedSlice (fun ω s y => Tail.component d
      (rawDriver (linearInput b (view H))) i s ω y) 0 1 (band k) =
      markedSlice (fun ω s y => Tail.component d (drive b H) i s ω y) 0 1 (active U k) := by
    funext z
    by_cases ht : 0 < z.2.1
    · by_cases hy : z.2.2.1 ∈ U
      · simp [markedSlice,active,band,indicator,Tail.component,rawDriver,linearInput,
          view,Couple.Lip.slice,drive,ht,hy]
      · simp [markedSlice,active,band,indicator,Tail.component,rawDriver,linearInput,
          hs _ _ _ hy,hy]
    · simp [markedSlice,indicator,ht]
  rw [he]
  exact j.2.2 i

omit m in
theorem drift_eq (hs : ∀ (s : ℝ≥0) ω y, y ∉ U → b ω (s,y) = 0)
    (a : Index) (M : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    drift a U M b H ω = potential a M (linearInput b (view H) ω) := by
  have hr : (box 1 univ).restrict (univ ×ˢ U) = box 1 U := by
    rw [box,Measure.restrict_restrict' (measurableSet_Ioc.prod MeasurableSet.univ),box]
    congr 1
    ext p
    simp [and_comm]
  rw [drift,← hr,setIntegral_eq_integral_of_forall_compl_eq_zero
    (show ∀ p : ℝ≥0 × ℝ, p ∉ univ ×ˢ U → drive b H p.1 ω p.2 = 0 by
      intro p hp
      have hy : p.2 ∉ U := fun h => hp ⟨mem_univ _,h⟩
      simp [drive,hs _ _ _ hy]),potential,mix,unit_slab,← box_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
    (μ := ((volume : Measure ℝ).comap NNReal.toReal).prod (volume : Measure ℝ))] with p hp
  simp [drive,hp.1.1,linearInput,view,Couple.Lip.slice,heatAtom,embed]
  rfl

end Unified.Local20.Cap
