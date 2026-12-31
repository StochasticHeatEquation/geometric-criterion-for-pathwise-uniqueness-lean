import Unified.Theory06.VagueRiesz

noncomputable section
open MeasureTheory Set TopologicalSpace Filter SheTheorem
open scoped Topology CompactlySupported
namespace Unified.Theory06.Vague

abbrev Test := C_c(ℝ, ℝ)
def tests : Set Test := countableTests.choose
instance testCountable : Countable ↥tests := countableTests.choose_spec.1.to_subtype
abbrev Code := ↥tests → ℝ

def code (μ : Measure ℝ) : Code := fun g => ∫ x, g.val x ∂μ

theorem compact_control (g : Test) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |g x| ≤ B * heatKernel 128 x := by
  obtain ⟨k,hk⟩ := compactBox g
  have p (x : ℝ) := heatKernel_pos (by norm_num : (0:ℝ) < 128) x
  have c : Continuous (fun x => |g x| / heatKernel 128 x) :=
    g.continuous.abs.div (continuous_heatKernel (by norm_num)) (fun x => (p x).ne')
  obtain ⟨B,h⟩ := (isCompact_Icc (a := -(k:ℝ)) (b := k)).image c |>.bddAbove
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  by_cases q : x ∈ Icc (-(k:ℝ)) k
  · exact (div_le_iff₀ (p x)).mp ((h (mem_image_of_mem _ q)).trans (le_max_left _ _))
  · rw [hk x q,abs_zero]
    exact mul_nonneg (le_max_right _ _) (p x).le

def vector (L : ℝ) (a : Part L) := code (a.val : Measure ℝ)
def hull (L : ℝ) := closure (range (vector L))
abbrev Chart (L : ℝ) := ↥(hull L)
def embed (L : ℝ) (a : Part L) : Chart L := ⟨vector L a,subset_closure (mem_range_self a)⟩

theorem compact_hull (L : ℝ) : IsCompact (hull L) := by
  choose B p h using fun g : ↥tests => compact_control g.val
  refine (isCompact_univ_pi (fun g : ↥tests =>
    isCompact_Icc (a := -(B g * L)) (b := B g * L))).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ (isClosed_set_pi fun _ _ => isClosed_Icc))
  rintro _ ⟨a,rfl⟩ g _
  apply abs_le.mp
  change |∫ x, g.val x ∂(a.val : Measure ℝ)| ≤ B g * L
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show Y a.val ≤ L from a.property) (p g))
  rw [Y,moment,← integral_const_mul]
  exact integral_mono g.val.integrable.norm ((moment_int a.val (by norm_num)).const_mul _)
    (fun x => by rw [Real.norm_eq_abs]; exact h g x)

instance chartCompact (L : ℝ) : CompactSpace (Chart L) :=
  isCompact_iff_compactSpace.mp (compact_hull L)

instance chartMetric (L : ℝ) : MetricSpace (Chart L) :=
  TopologicalSpace.metrizableSpaceMetric (Chart L)

theorem embed_dense (L : ℝ) : DenseRange (embed L) := by
  intro x
  rw [closure_subtype]
  exact closure_mono (show range (vector L) ⊆ Subtype.val '' range (embed L) from by
    rintro _ ⟨a,rfl⟩
    exact ⟨embed L a,mem_range_self a,rfl⟩) x.property

theorem code_represents (L : ℝ) (x : Chart L) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ code μ = x.val ∧
      ∃ seq : ℕ → Part L, realVague (fun n => ((seq n).val : Measure ℝ)) μ := by
  obtain ⟨s,t⟩ := approx_dense (embed_dense L) x
  let m := fun n => ((s n).val : Measure ℝ)
  have v : Tendsto (fun n => code (m n)) atTop (𝓝 x.val) :=
    (continuous_subtypeVal.tendsto x).comp t
  have h := countableTests.choose_spec.2 m (fun _ => inferInstance) (fun g hg =>
    ⟨x.val ⟨g,hg⟩,tendsto_pi_nhds.mp v ⟨g,hg⟩⟩)
  obtain ⟨μ,p,b⟩ := representLimit m (fun _ => inferInstance) h
  exact ⟨μ,p,funext fun g => tendsto_nhds_unique (b g.val) (tendsto_pi_nhds.mp v g),s,b⟩

theorem compact_finite {F : ℕ → State → ℝ} {C : ℝ}
    (hu : ∀ L, modulus (embed L) (restrict F L)) (b : familyBound F C) (a : Tail F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, f 0 = 0 ∧ boundedV f ∧ normV f ≤ C ∧
      OnLevels (F ∘ φ) f ∧ uniformExtensions embed (F ∘ φ) f ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, outer L ε f) ∧
      Tendsto (fun n => normV (F (φ n) - f)) atTop (𝓝 0) :=
  weighted_vague_compactness embed_dense hu b a

end Unified.Theory06.Vague
