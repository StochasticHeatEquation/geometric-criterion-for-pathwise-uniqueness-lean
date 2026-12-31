import JointTransport.SpectralGap

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s b S θ : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law} {f : ℝ → ℝ}


def reads (g : Theory06.Vague.Test) (μ : FM) := ∫ y, g y ∂(μ : Measure ℝ)

def nearTests (Φ : FM → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (g : Fin m → Theory06.Vague.Test) (δ : ℝ), 0 < δ ∧
      ∀ μ ν : Physical.State, Y μ ≤ L → Y ν ≤ L →
        (∀ i, |reads (g i) μ.val - reads (g i) ν.val| < δ) → |Φ μ.val - Φ ν.val| ≤ ε

theorem Spectral.at_zero (e : Spectral K k ρ Φ) : Φ 0 = 0 := by
  refine le_antisymm ((e.weight 0).2.trans ?_) (e.weight 0).1
  rw [wide,moment_zero,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),zero_mul]

theorem Spectral.combined (e : Spectral K k ρ Φ) (hs : 0 ≤ S)
    (h : spectralHolder Φ S θ) :
    CombinedBound V (modulus Y cost θ) (fun a => Φ a.val) (1+S) := by
  refine ⟨1,S,zero_le_one,hs,le_rfl,?_,?_⟩
  · intro x
    rw [abs_of_nonneg (e.weight x.val).1,one_mul,weight_formula]
    exact (e.weight x.val).2
  · intro x y
    have ext (z : Option Physical.State) :
        extZero (fun a : Physical.State => Φ a.val) z = Φ (state z) := by
      cases z with
      | none => exact e.at_zero.symm
      | some z => rfl
    have val (z : Option Physical.State) : extZero Y z = moment (state z) 128 := by
      cases z with
      | none => exact (moment_zero 128).symm
      | some z => rfl
    rw [ext,ext,modulus,val,val,← mul_assoc]
    exact h (state x) (state y)

theorem Spectral.test_control (e : Spectral K k ρ Φ) (hb : b ∈ Ioc (0:ℝ) 1)
    (sm : testSmoothing (transition K k b) θ) (hs : 0 ≤ S)
    (h : spectralHolder Φ S θ) : nearTests Φ := by
  let q : Physical.State → ℝ := fun a => Φ a.val
  have hm : Measurable q := e.meas.comp measurable_subtypeVal
  have idq : restoreZero 0 q = Φ := by
    funext μ
    by_cases hz : μ = 0
    · rw [hz,restoreZero_zero,e.at_zero]
    exact restoreZero_val q ⟨μ,hz⟩
  have eq (μ : Physical.State) : act (transition K k b) q μ = b^ρ * Φ μ.val := by
    rw [← read_act hm,idq,e.eigen b hb]
  intro L hL ε he
  have hr := Real.rpow_pos_of_pos hb.1 ρ
  obtain ⟨m,g,δ,hd,hc,hk,hg⟩ := sm (fun _ => q) (1+S) (fun _ => hm)
    (fun _ => e.combined hs h) L hL _ (mul_pos hr he)
  refine ⟨m,fun j => ⟨⟨g j,(hc j).continuous⟩,hk j⟩,δ,hd,?_⟩
  intro μ ν hm hn ht
  have ht' := hg μ hm ν hn ht 0
  rw [eq,eq,← mul_sub,abs_mul,abs_of_pos hr] at ht'
  exact (mul_le_mul_iff_right₀ hr).mp ht'

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.reads
#print axioms Unified.JointTransport.Rigidity.reads
#check @Unified.JointTransport.Rigidity.nearTests
#print axioms Unified.JointTransport.Rigidity.nearTests
#check @Unified.JointTransport.Rigidity.Spectral.at_zero
#print axioms Unified.JointTransport.Rigidity.Spectral.at_zero
#check @Unified.JointTransport.Rigidity.Spectral.combined
#print axioms Unified.JointTransport.Rigidity.Spectral.combined
#check @Unified.JointTransport.Rigidity.Spectral.test_control
#print axioms Unified.JointTransport.Rigidity.Spectral.test_control
