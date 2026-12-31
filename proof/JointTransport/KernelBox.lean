import JointTransport.MarginalCompactness
import JointTransport.ChartValue

/- Connect single-state estimates to each of the given solutions.
Kernel laws are used only for individual marginals of the original pair. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

/-- The fixed-time slice of the actual transition kernel. The reader may
depend on the deterministic time and on the starting state. -/
def kernelBox (K : Law) (L k s : ℝ) : Prop :=
  ∃ p : FM → FM → Profile, (∀ μ ∈ {μ | inBox L μ}, Measurable (p μ)) ∧
    (∀ μ, inBox L μ → ∀ᵐ ν ∂K s.toNNReal μ,
      density (read (p μ ν)) = (focus (1-s) k 0 ν : Measure ℝ)) ∧
    IsTightMeasureSet {((K s.toNNReal μ).map (p μ)) | μ ∈ {ν | inBox L ν}} ∧
    IsTightMeasureSet {((K s.toNNReal μ).map (fun ν => moment (focus (1-s) k 0 ν) 128)) |
      μ ∈ {ν | inBox L ν}}

theorem kernelBox.marginals (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : kernelBox (orderedKernel.{v} i hg) L k s) : boxMarginals.{v} i γ L k s := by
  intro Ω m P pr F rc ic μ X u starts same
  obtain ⟨p,mp,hp,tp,ty⟩ := h
  let K := orderedKernel.{v} i hg
  let x n := X n s.toNNReal
  have hx n := (Unified.JointTransport.Rigidity.marginals hg (same n)).1
  have mx (n) : Measurable (x n) :=
    ((hx n).1.adapted s.toNNReal).mono ((F n).le _) le_rfl
  have leq (n) : (P n).map (x n) = K s.toNNReal (μ n) := (hx n).2.1 _
  have qm (n) : QuasiMeasurePreserving (x n) (P n) (K s.toNNReal (μ n)) :=
    ⟨(mx n).aemeasurable, by rw [leq n]⟩
  let r (n : ℕ) := p (μ n) ∘ x n
  have mr (n) : Measurable (r n) := (mp _ (starts n)).comp (mx n)
  refine ⟨r,mr,fun n => (qm n).ae (hp _ (starts n)),tp.subset ?_,ty.subset ?_⟩
  · rintro _ ⟨n,rfl⟩
    refine ⟨μ n,starts n,?_⟩
    change (K s.toNNReal (μ n)).map (p (μ n)) = _
    rw [← leq n,Measure.map_map (mp _ (starts n)) (mx n)]
  · rintro _ ⟨n,rfl⟩
    refine ⟨μ n,starts n,?_⟩
    let f := fun ν => moment (focus (1-s) k 0 ν) 128
    have mf : Measurable f := (moment_meas (by norm_num : (0:ℝ) < 128)).comp
      (focus_meas _ _ _)
    change (K s.toNNReal (μ n)).map f = (P n).map (f ∘ x n)
    rw [← leq n,Measure.map_map mf (mx n)]

theorem spectral_of_normalization {K : Law}
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ) (h0 : Φ 0 = 0)
    (hn : ∀ μ, 0 ≤ Φ μ)
    (unit : IsLUB (range fun μ : Local17.Physical.State => Φ μ.val / wide μ.val) 1)
    (lo : ∀ y : ℝ, 0 < y → (∃ μ, inBox y μ) →
      ∃ a : ℝ, 0 < a ∧ ∀ μ, inBox y μ → a ≤ Φ μ)
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b Φ μ = b ^ ρ * Φ μ) :
    Spectral K k ρ Φ := by
  refine ⟨hr,hm,fun μ => ⟨hn μ,?_⟩,?_,eig⟩
  · by_cases hz : μ = 0
    · rw [hz,h0]
      exact Theory06.Vague.v_nonneg 0
    have pos : 0 < wide μ := Theory06.Vague.v_pos hz
    have b : Φ μ / wide μ ≤ 1 :=
      unit.1 (mem_range_self (⟨μ,hz⟩ : Local17.Physical.State))
    exact (div_le_one pos).mp b
  · intro y hy
    by_cases hex : ∃ μ, inBox y μ
    · exact lo y hy hex
    · exact ⟨1,one_pos,fun μ hμ => False.elim (hex ⟨μ,hμ⟩)⟩

theorem spectral_of_actual_witness {K : Law}
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ)
    (hw : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ) (hb : positiveBoxes Φ)
    (he : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b Φ μ = b ^ ρ * Φ μ) :
    Spectral K k ρ Φ := ⟨hr,hm,hw,hb,he⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.kernelBox.marginals
#print axioms Unified.JointTransport.Rigidity.kernelBox.marginals
#check @Unified.JointTransport.Rigidity.spectral_of_normalization
#print axioms Unified.JointTransport.Rigidity.spectral_of_normalization
#check @Unified.JointTransport.Rigidity.spectral_of_actual_witness
#print axioms Unified.JointTransport.Rigidity.spectral_of_actual_witness
