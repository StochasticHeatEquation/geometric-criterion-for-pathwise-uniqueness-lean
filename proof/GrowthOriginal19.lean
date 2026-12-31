import GrowthOrdered19

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal
namespace SHEUnified.DC30.Growth19
universe v w
variable {α γ ρ c C H ε : ℝ}

theorem original (shape : Real.sqrt (3/2)-1/2 < powerIndex α γ → L29Shape.ShapeStatement α (α*γ))
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U : ℝ, 1 ≤ U ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (ξ : ℝ) (A : Set ℝ) (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        0 < ξ → ξ ≤ η → A.OrdConnected → Set.Icc (-R) R ⊆ A →
        c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        ((α = 2 ∧ A = Set.univ ∧ ∃ W : WhiteNoise P F,
          WhiteEquation W (shifted Set.univ ξ γ) μ X u ∧
          WhiteEquation W (shifted Set.univ ξ γ) ν Y v) ∨
        (Bornology.IsBounded A ∧ ∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F),
          α = δ.val ∧ JumpEquation N (shifted A ξ γ) μ X u ∧
          JumpEquation N (shifted A ξ γ) ν Y v)) →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w |
          ∀ t ∈ Set.Icc 0 (1-h),
            U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_growth shape ha hu hg hγ ret hk c C hc hcC H ε hH he).1

theorem original_family (family : ShapeFamily)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U : ℝ, 1 ≤ U ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (ξ : ℝ) (A : Set ℝ) (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        0 < ξ → ξ ≤ η → A.OrdConnected → Set.Icc (-R) R ⊆ A →
        c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        ((α = 2 ∧ A = Set.univ ∧ ∃ W : WhiteNoise P F,
          WhiteEquation W (shifted Set.univ ξ γ) μ X u ∧
          WhiteEquation W (shifted Set.univ ξ γ) ν Y v) ∨
        (Bornology.IsBounded A ∧ ∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F),
          α = δ.val ∧ JumpEquation N (shifted A ξ γ) μ X u ∧
          JumpEquation N (shifted A ξ γ) ν Y v)) →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w |
          ∀ t ∈ Set.Icc 0 (1-h),
            U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_family family ha hu hg hγ ret hk c C hc hcC H ε hH he).1

theorem original_dual (dual : L29Shape.DualStatement)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U : ℝ, 1 ≤ U ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (ξ : ℝ) (A : Set ℝ) (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        0 < ξ → ξ ≤ η → A.OrdConnected → Set.Icc (-R) R ⊆ A →
        c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        ((α = 2 ∧ A = Set.univ ∧ ∃ W : WhiteNoise P F,
          WhiteEquation W (shifted Set.univ ξ γ) μ X u ∧
          WhiteEquation W (shifted Set.univ ξ γ) ν Y v) ∨
        (Bornology.IsBounded A ∧ ∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F),
          α = δ.val ∧ JumpEquation N (shifted A ξ γ) μ X u ∧
          JumpEquation N (shifted A ξ γ) ν Y v)) →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w |
          ∀ t ∈ Set.Icc 0 (1-h),
            U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_dual dual ha hu hg hγ ret hk c C hc hcC H ε hH he).1

theorem original_low (hl : powerIndex α γ ≤ Real.sqrt (3/2)-1/2)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U : ℝ, 1 ≤ U ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (ξ : ℝ) (A : Set ℝ) (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        0 < ξ → ξ ≤ η → A.OrdConnected → Set.Icc (-R) R ⊆ A →
        c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        ((α = 2 ∧ A = Set.univ ∧ ∃ W : WhiteNoise P F,
          WhiteEquation W (shifted Set.univ ξ γ) μ X u ∧
          WhiteEquation W (shifted Set.univ ξ γ) ν Y v) ∨
        (Bornology.IsBounded A ∧ ∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F),
          α = δ.val ∧ JumpEquation N (shifted A ξ γ) μ X u ∧
          JumpEquation N (shifted A ξ γ) ν Y v)) →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w |
          ∀ t ∈ Set.Icc 0 (1-h),
            U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_low hl ha hu hg hγ ret hk c C hc hcC H ε hH he).1

theorem original_weak (shape : Real.sqrt (3/2)-1/2 < powerIndex α γ → L29Shape.ShapeStatement α (α*γ))
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U δ : ℝ, 1 ≤ U ∧ 0 < δ ∧ ∀ J : ℕ,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    h ≤ δ → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α)
        (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A → c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w | ∀ t ∈ Set.Icc 0 (1-h),
          U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_growth shape ha hu hg hγ ret hk c C hc hcC H ε hH he).2

theorem original_weak_family (family : ShapeFamily)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U δ : ℝ, 1 ≤ U ∧ 0 < δ ∧ ∀ J : ℕ,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    h ≤ δ → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α)
        (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A → c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w | ∀ t ∈ Set.Icc 0 (1-h),
          U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_family family ha hu hg hγ ret hk c C hc hcC H ε hH he).2

theorem original_weak_dual (dual : L29Shape.DualStatement)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U δ : ℝ, 1 ≤ U ∧ 0 < δ ∧ ∀ J : ℕ,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    h ≤ δ → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α)
        (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A → c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w | ∀ t ∈ Set.Icc 0 (1-h),
          U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_dual dual ha hu hg hγ ret hk c C hc hcC H ε hH he).2

theorem original_weak_low (hl : powerIndex α γ ≤ Real.sqrt (3/2)-1/2)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (hc : 0 < c) (hcC : c < C) (hH : powerIndex α γ + 1/2 < H) (he : 0 < ε) :
  let k := (3-α)/(2*(α-α*γ))
  let a := k + 1/2
  ∃ U δ : ℝ, 1 ≤ U ∧ 0 < δ ∧ ∀ J : ℕ,
    let h : ℝ := ((2:ℝ)^J)⁻¹
    h ≤ δ → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α)
        (d : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
        (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A → c*h^a ≤ d → d ≤ C*h^a →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*h^2) →
        (∀ s ∈ Set.Icc h 1, (∫⁻ y, ENNReal.ofReal (heatKernel (100*s) (-y))
          ∂ν.toMeasure) ≤ ENNReal.ofReal (C*s^k)) →
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
        let M := fun (w : Ω) (t : ℝ≥0) => ((X t w).mass : ℝ) - ((Y t w).mass : ℝ)
        let Q := P.withDensity (fun w => ENNReal.ofReal (M w 2 / d))
        let E := {w | ∀ t ∈ Set.Icc 0 (1-h),
          U⁻¹ * (h+t)^H ≤ M w t.toNNReal ∧ M w t.toNNReal ≤ U}
        IsProbabilityMeasure Q ∧ MeasurableSet[F 2] E ∧ 1-ε ≤ Q.real E :=
  (ordered_low hl ha hu hg hγ ret hk c C hc hcC H ε hH he).2

end SHEUnified.DC30.Growth19
end
