import L44.PathLaw

/-! A signed, deterministic input density may be absorbed into the
signed potential. No alteration to the actual predictable multiplier
is required. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

theorem act_sub_ae {d θ : ℝ} {f g : Test}
    (hk : Rows (box T univ) θ (spread K d))
    (hf : Integrable f (box T univ)) (hg : Integrable g (box T univ)) :
    ∀ᵐ z ∂box T univ, act (box T univ) (spread K d) (f-g) z =
      act (box T univ) (spread K d) f z - act (box T univ) (spread K d) g z := by
  filter_upwards [(hk.prod hf).prod_left_ae,(hk.prod hg).prod_left_ae] with z hx hy
  simp only [act,Pi.sub_apply,sub_mul]
  exact integral_sub hx hy

theorem act_add_ae {d θ : ℝ} {f g : Test}
    (hk : Rows (box T univ) θ (spread K d))
    (hf : Integrable f (box T univ)) (hg : Integrable g (box T univ)) :
    ∀ᵐ z ∂box T univ, act (box T univ) (spread K d) (f+g) z =
      act (box T univ) (spread K d) f z + act (box T univ) (spread K d) g z := by
  filter_upwards [(hk.prod hf).prod_left_ae,(hk.prod hg).prod_left_ae] with z hx hy
  simp only [act,Pi.add_apply,add_mul]
  exact integral_add hx hy

theorem stationary_change {θ : ℝ} {g j w : Test}
    (η : FiniteMeasure ℝ) (μ : Measure Point) (f : Point → ℝ)
    (h0 : Rows (box T univ) θ (spread K 0))
    (hg : Integrable g (box T univ)) (hj : Integrable j (box T univ))
    (he : ∀ᵐ z ∂box T univ, w z = birthTotal η T μ f g K 0 z -
      act (box T univ) (spread K 0) j z) :
    ∀ᵐ z ∂box T univ, w z = birthTotal η T μ f 0 K 0 z -
      act (box T univ) (spread K 0) (j-g) z := by
  filter_upwards [he,act_sub_ae h0 hj hg] with z hz hn
  have hzero : act (box T univ) (spread K 0) 0 z = 0 := by simp [act]
  rw [hz,hn,birthTotal,birthTotal,hzero]
  abel

theorem tested_change {g j k φ ψ : Test}
    (η : FiniteMeasure ℝ) (μ : Measure Point) (f : Point → ℝ)
    (hg : Integrable g (box T univ)) (hj : Integrable j (box T univ))
    (hk : Integrable k (box T univ))
    (hφ : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ 1)
    (hψ : Measurable ψ) (hc : ∀ z, ‖ψ z‖ ≤ 1)
    (he : testTotal η T μ f 0 φ - (∫ x, (j - g) x * φ x ∂box T univ) =
      testTotal η T μ f 0 ψ + ∫ x, (k+g) x * ψ x ∂box T univ) :
    testTotal η T μ f g φ - (∫ x, j x * φ x ∂box T univ) =
      testTotal η T μ f g ψ + ∫ x, k x * ψ x ∂box T univ := by
  have h1 := hj.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  have h2 := hg.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  have h3 := hk.mul_bdd hψ.aestronglyMeasurable (ae_of_all _ hc)
  have h4 := hg.mul_bdd hψ.aestronglyMeasurable (ae_of_all _ hc)
  simp only [testTotal,Pi.zero_apply,zero_mul,integral_zero,Pi.sub_apply,Pi.add_apply,
    sub_mul,add_mul,integral_sub h1 h2,integral_add h3 h4] at he
  unfold testTotal
  linarith only [he]

def RingBound (B : TestFamily) : Prop :=
  ∀ (S : ℝ≥0) E, E ∈ ringSets → Measurable (B S (oneSet E)) ∧ ∀ z, ‖B S (oneSet E) z‖ ≤ 1

theorem PathIdentity.absorb {d θ : ℝ} {g : Test}
    (h : PathIdentity K B T d 0) (hd : 0 < d)
    (h0 : Rows (box T univ) θ (spread K 0))
    (hrate : Rows (box T univ) (rowLimit d T) (spread K d)) (hb : RingBound B) :
    PathIdentity K B T d g := by
  intro η μ hμ f j w hf hg hj hw he
  have hj' : Integrable (j-g) (box T univ) := hj.sub hg
  have e := stationary_change η μ f h0 hg hj he
  obtain ⟨hfield,htest⟩ := h η μ hμ f (j-g) w hf (by simp) hj' hw e
  let k : Test := fun x => d * w x - j x
  have hk : Integrable k (box T univ) := (hw.const_mul d).sub hj
  have eq : (fun x => d * w x - (j-g) x) = k + g := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,k]
    abel
  constructor
  · filter_upwards [hfield,act_add_ae hrate hk hg] with z hz hx
    have hzero : act (box T univ) (spread K d) 0 z = 0 := by simp [act]
    rw [eq,hx,birthTotal,hzero] at hz
    rw [hz,birthTotal]
    change _ = _ + act (box T univ) (spread K d) k z
    abel
  intro S hS E hE
  have ho := htest S hS E hE
  obtain ⟨hm,hn⟩ := hb S E hE
  apply tested_change η μ f hg hj hk hm hn (damped_meas d S hm) (damped_bound hd.le S hn)
  rw [← eq]
  exact ho

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.tested_change
#print axioms Unified.DotTakeover.L44.PathIdentity.absorb
