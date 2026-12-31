import Unified.DotTakeover.GroupBoxStep

/- Compact sets depend on the common moment bounds and the exponent.
   In particular they do not depend on a choice of probability space. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight

variable {J : Type*} {Ω : J → Type*} [m : ∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {f : ∀ i, Ω i → ℝ → ℝ} {H C : ℝ} {n : ℕ}

structure Control (P : ∀ i, Measure (Ω i)) (f : ∀ i, Ω i → ℝ → ℝ)
    (n : ℕ) (H C : ℝ) : Prop where
  nonneg : 0 ≤ C
  joint : ∀ i, Measurable (Function.uncurry (f i))
  integrable : ∀ i, ∀ᵐ w ∂P i, Integrable (f i w)
  mean : ∀ i, ∀ x ∈ interval n, (∫⁻ w, ‖f i w x‖ₑ ∂P i) ≤ ENNReal.ofReal C
  diff : ∀ i, ∀ x ∈ interval n, ∀ y ∈ interval n, |x-y| ≤ 1 →
    (∫⁻ w, ‖f i w x - f i w y‖ₑ ∂P i) ≤ ENNReal.ofReal (C * |x-y|^H)

theorem tight_section (hH : 0 < H) (h : Control P f n H C) :
    TightAll P (fun i w => (pack (f i w)).val n) := by
  apply all_approx
  intro r hr ε hε
  obtain ⟨d,hd,hd',he⟩ := small_mesh n hH C
    (ENNReal.mul_pos hε.ne' (ENNReal.ofReal_pos.mpr hr).ne')
  obtain ⟨S,hS,hs,q,hq,hq'⟩ := mesh n hd
  let := hS.fintype
  let Y := fun i (w : Ω i) (x : S) => f i w x.val
  have hy : TightAll P Y := by
    refine all_countable (E:=fun _ : S => ℝ) (X:=Y) fun x => ?_
    apply all_moment (B:=ENNReal.ofReal C) ENNReal.ofReal_ne_top
    · intro i
      exact ((h.joint i).comp (show Measurable (fun w : Ω i => (w,x.val)) from
        measurable_id.prodMk measurable_const)).eNorm.aemeasurable
    exact fun i => h.mean i x.val (hs x.property)
  refine ⟨_,hy.image (step n hq).continuous_of_finiteDimensional,fun i => ?_⟩
  exact error_probability hs hq hq' hd' h.nonneg hH (f i) (h.joint i) (h.integrable i)
    (h.diff i) hr he

theorem tight_local (hH : 0 < H) (h : ∀ n, ∃ C, Control P f n H C) :
    TightAll P (fun i w => pack (f i w)) := by
  let Y : ∀ i, Ω i → ∀ n, Block n := fun i w n => (pack (f i w)).val n
  have ht : TightAll P Y := by
    apply all_countable (ι:=ℕ) (J:=J) (Ωn:=Ω) (mn:=m) (E:=fun n => (Block n : Type)) (Pn:=P) (X:=Y)
    intro n
    exact tight_section (P:=P) (f:=f) (n:=n) hH (h n).choose_spec
  intro ε hε
  obtain ⟨K,hK,hk⟩ := ht ε hε
  have hi : IsCompact ((fun e : LocalL1 => e.val) ⁻¹' K) :=
    consistent_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  exact ⟨_,hi,hk⟩

end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.tight_section
#print axioms SHEClosed.Actual.BoxTight.tight_local
