import Unified.Theory06.VagueChart

noncomputable section
open MeasureTheory Set TopologicalSpace Filter
open scoped Topology CompactlySupported
namespace Unified.Theory06.Vague

/-- Interleave the sequence with its proposed limit. The countable
tests certify convergence of all tests, and the odd terms fix the limit. -/
theorem code_vague {seq : ℕ → Measure ℝ} {μ : Measure ℝ}
    (fin : ∀ n, IsLocallyFiniteMeasure (seq n)) [IsLocallyFiniteMeasure μ] :
    Tendsto (fun n => code (seq n)) atTop (𝓝 (code μ)) ↔ realVague seq μ := by
  refine ⟨fun t g => ?_,fun v => tendsto_pi_nhds.mpr fun g => v g.val⟩
  let s (n : ℕ) := if n % 2 = 0 then seq (n/2) else μ
  have fs (n : ℕ) : IsLocallyFiniteMeasure (s n) := by
    unfold s
    split
    · exact fin _
    · infer_instance
  have sub : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have ts : Tendsto (fun n => code (s n)) atTop (𝓝 (code μ)) := by
    intro S hS
    change ∀ᶠ n in atTop, code (s n) ∈ S
    filter_upwards [(t.comp sub).eventually_mem hS] with n hn
    unfold s
    split
    · exact hn
    · exact mem_of_mem_nhds hS
  obtain ⟨l,tl⟩ := countableTests.choose_spec.2 s fs (fun f hf =>
    ⟨_,tendsto_pi_nhds.mp ts ⟨f,hf⟩⟩) g
  have te : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun _ => by dsimp; omega) tendsto_id
  have to' : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by dsimp; omega) tendsto_id
  have odd : Tendsto (fun _ : ℕ => ∫ x, g x ∂μ) atTop (𝓝 l) :=
    (tl.comp to').congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply,s,ite_eq_right (show ¬ (2*n+1)%2 = 0 by omega)])
  rw [← tendsto_nhds_unique odd tendsto_const_nhds]
  exact (tl.comp te).congr' (Eventually.of_forall fun n => by
    simp only [Function.comp_apply,s,ite_eq_left (show (2*n)%2 = 0 by omega),
      show 2*n/2 = n by omega])

theorem code_inj {μ ν : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] (e : code μ = code ν) : μ = ν := by
  have t : Tendsto (fun _ : ℕ => code μ) atTop (𝓝 (code ν)) := by
    rw [e]; exact tendsto_const_nhds
  have a := (code_vague (seq := fun _ => μ) (fun _ => inferInstance)).mp t
  exact Measure.ext_of_integral_eq_on_compactlySupported fun g =>
    tendsto_nhds_unique tendsto_const_nhds (a g)

theorem embed_inj (L : ℝ) : Function.Injective (embed L) := by
  intro a b e
  exact Subtype.ext (Subtype.ext (code_inj (μ := (a.val : Measure ℝ))
    (ν := (b.val : Measure ℝ)) (congrArg Subtype.val e)))

theorem hull_mono {L R : ℝ} (h : L ≤ R) : hull L ⊆ hull R := by
  apply closure_mono
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a.val,le_trans (show Y a.val ≤ L from a.property) h⟩,rfl⟩

def inclusion {L R : ℝ} (h : L ≤ R) (x : Chart L) : Chart R :=
  ⟨x.val,hull_mono h x.property⟩

theorem compatible {L R : ℝ} (h : L ≤ R) {f : State → ℝ}
    {g : Chart L → ℝ} {l : Chart R → ℝ} (a : Extends embed f L g)
    (b : Extends embed f R l) (x : Chart L) : g x = l (inclusion h x) :=
  consistent embed_dense h (i := inclusion h) (continuous_subtypeVal.subtype_mk _)
    (fun _ => rfl) a b x

end Unified.Theory06.Vague
