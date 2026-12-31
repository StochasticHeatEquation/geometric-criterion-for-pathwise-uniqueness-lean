import G19KilledSuccess
import G19KilledClock

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Killed
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C Cminus : Set Ω} {Θ : Ω → Ω}
    {D : Dynamics Ω t T} {α : ℝ} {b : Field Ω}

structure BoundedKernels (D : Dynamics Ω t T) : Prop where
  vector : KernelBound D.kernel
  scalar : ∀ s ∈ Icc t T, KernelBound (D.massKernel s)

structure IntegralRules (D : Dynamics Ω t T) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (C : Set Ω) (Θ : Ω → Ω) (α : ℝ) : Prop where
  vector : RestrictedRule P F C Θ t T α D.vector
  scalar : RestrictedRule P F C Θ t T α D.scalar

theorem future_of_rules (ha : α ≤ 2) (bk : BoundedKernels D)
    (hb : BoundedMultiplier F t T α b) (ir : IntegralRules D P F C Θ α) :
    Future D P F C Θ b :=
  ⟨restricts_of_rule ha ir.vector bk.vector hb,
    fun s hs => restricts_of_rule ha ir.scalar (bk.scalar s hs) hb⟩

/-- Specialize the restricted integral rule only after checking the two
convolution clocks. The multiplier on the right is never transported by Θ.
Uniqueness is applied at a measurable masked start. -/
theorem success_of_rules (ha : 1 < α ∧ α ≤ 2) (bk : BoundedKernels D)
    (co : Consistent D P) (tr : Transport P C Θ)
    (hc : MeasurableSet[F t] C) (ca : causal F C Θ t T)
    (maps : MapsTo Θ C Cminus) (ht : t ≤ T)
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    (mμ : Measurable[F t] μp) (hμ : ∀ᵐ w ∂P.restrict C, μm (Θ w) = μp w)
    (bmok : BoundedMultiplier F t T α bm) (bpok : BoundedMultiplier F t T α bp)
    (hb : ∀ᵐ z ∂(P.restrict C).prod (strip t T), read bm (Θ z.1) z.2 = read bp z.1 z.2)
    (irm : IntegralRules D P F C Θ α) (irp : IntegralRules D P F C id α)
    (uniq : ∀ μ : Start Ω, Measurable[F t] μ → FieldUnique D P F μ bp)
    (hm : Mild D P F μm bm um Ym) (hp : Mild D P F μp bp up Yp)
    (ym : Right P t T Ym) (yp : Right P t T Yp)
    (mm : Right P t T Mm) (mp : Right P t T Mp) (em : FixedPull P C Θ t T Mm Mp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cminus Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have masked : Measurable[F t] (C.indicator μp) := mμ.indicator hc
  exact killed_success_pullback co tr hc ca maps ht hμ hb
    (future_of_rules ha.2 bk bmok irm) (future_of_rules ha.2 bk bpok irp)
    (uniq _ masked) hm hp ym yp mm mp em

end SHEUnified.Group19.Killed
end

#check @SHEUnified.Group19.Killed.BoundedKernels
#print axioms SHEUnified.Group19.Killed.BoundedKernels
#check @SHEUnified.Group19.Killed.IntegralRules
#print axioms SHEUnified.Group19.Killed.IntegralRules
#check @SHEUnified.Group19.Killed.future_of_rules
#print axioms SHEUnified.Group19.Killed.future_of_rules
#check @SHEUnified.Group19.Killed.success_of_rules
#print axioms SHEUnified.Group19.Killed.success_of_rules
