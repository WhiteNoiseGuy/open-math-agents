import FormalConjectures.Millennium.Poincare
import Mathlib

-- Reduction PoincareConjecture.poincare_conjecture.variants.dimension_two.R3 of PoincareConjecture — dimension two
-- Credit: @WhiteNoiseGuy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two-dimensional Poincaré conjecture through a double cover, without van Kampen

A surface homotopy equivalent to the two-sphere is compact (`H1`, `H2`: top homology) and simply
connected. By the normal form of closed surfaces (`H3`) it is the sphere or a one-vertex polygon
with `2k ≥ 2` sides glued in pairs. In the second case the polygon space has a connected double
cover (`H4`): the cover belonging to the homomorphism that sends every letter to the generator of
`ℤ/2`, well defined because the relator has even length. A covering of a simply connected space by
a path-connected space is injective (path lifting and homotopy lifting, already in Mathlib), so
the double cover cannot exist and only the sphere remains.

This replaces the full van Kampen presentation of `π₁` (step `R1.H4.R1.H2.R1.H2`, which needs a
Seifert–van Kampen theorem that Mathlib lacks) by the existence of one explicit covering.
`H1` and `H2` are word for word the proved steps `R1.H1` and `R1.H2`. The simple connectivity of
the sphere below is the proof of step `R1.H3` by @dk8827, copied verbatim.
-/

open Metric Filter Set Polynomial
open scoped unitInterval BigOperators

namespace OMA.SphereLoops



private theorem radial_mem (y : (EuclideanSpace ℝ (Fin 3))) (hy : y ≠ 0) : (‖y‖⁻¹ • y) ∈ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  change dist ((‖y‖⁻¹ • y)) 0 = 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hn.ne']

private theorem radial_fixed (x : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) : (‖(x : (EuclideanSpace ℝ (Fin 3)))‖⁻¹ • (x : (EuclideanSpace ℝ (Fin 3)))) = x := by
  rw [norm_eq_of_mem_sphere x, inv_one, one_smul]

private theorem radial_continuous : ContinuousOn (fun y : (EuclideanSpace ℝ (Fin 3)) => ‖y‖⁻¹ • y) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  exact (continuous_norm.continuousOn.inv₀
    (fun _ hy => norm_ne_zero_iff.2 (by simpa using hy))).smul continuous_id.continuousOn

private theorem bernstein_coord (n : ℕ) (f : C(I, (EuclideanSpace ℝ (Fin 3)))) :
    ∃ P : ℝ[X], ∀ t : I, P.eval (t : ℝ) = bernsteinApproximation n f t 0 := by
  let l : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨∑ k : Fin (n + 1), C (l (f (bernstein.z k))) *
    bernsteinPolynomial ℝ n k, fun t => ?_⟩
  change _ = l (bernsteinApproximation n f t)
  rw [bernsteinApproximation.apply, map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp [bernstein, Polynomial.toContinuousMapOn, Polynomial.toContinuousMap, mul_comm]

private theorem radial_ratio (u : (EuclideanSpace ℝ (Fin 3))) (hu : u ≠ 0) :
    (‖u‖⁻¹ • u) 2 / (‖u‖⁻¹ • u) 1 = u 2 / u 1 := by
  change ((‖u‖ : ℝ)⁻¹ * u 2) / ((‖u‖ : ℝ)⁻¹ * u 1) = _
  exact mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hu))

private theorem omits_point (g : C(I, (EuclideanSpace ℝ (Fin 3)))) (hn : ∀ t, g t ≠ 0)
    (P : ℝ[X]) (hP : ∀ t : I, P.eval (t : ℝ) = g t 0) :
    ∃ y : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1), ∀ t : I, (‖(g t)‖⁻¹ • (g t)) ≠ (y : (EuclideanSpace ℝ (Fin 3))) := by
  classical
  by_cases h : P = 0
  · let w : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 ![1, 0, 0]
    have hw : w ≠ 0 := by
      intro he
      have h0 := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 0) he
      norm_num [w] at h0
    refine ⟨⟨(‖w‖⁻¹ • w), radial_mem w hw⟩, fun t he => ?_⟩
    have h0 : g t 0 = 0 := by simp [← hP t, h]
    have he0 := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 0) he
    change ‖g t‖⁻¹ * g t 0 = ‖w‖⁻¹ * 1 at he0
    have hp : 0 < (‖w‖ : ℝ)⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
    rw [h0, mul_zero, mul_one] at he0
    exact hp.ne' he0.symm
  · have ht : Set.Finite {t : I | P.eval (t : ℝ) = 0} :=
      (Polynomial.finite_setOfPred_isRoot h).preimage Subtype.val_injective.injOn
    let ratio (t : I) := g t 2 / g t 1
    obtain ⟨r, hr⟩ := (ht.image ratio).exists_notMem
    let w : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 ![0, 1, r]
    have hw : w ≠ 0 := by
      intro he
      have h1 := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 1) he
      norm_num [w] at h1
    refine ⟨⟨(‖w‖⁻¹ • w), radial_mem w hw⟩, fun t he => ?_⟩
    have he0 := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 0) he
    change ‖g t‖⁻¹ * g t 0 = ‖w‖⁻¹ * 0 at he0
    have ht0 : P.eval (t : ℝ) = 0 := by
      rw [hP]
      rw [mul_zero] at he0
      exact (mul_eq_zero.1 he0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hn t)))
    have heR := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 2 / x 1) he
    rw [radial_ratio _ (hn t), radial_ratio w hw] at heR
    change ratio t = r / 1 at heR
    exact hr ⟨t, ht0, by simpa using heR⟩

private theorem homotopic_omitting {x : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)} (p : Path x x) :
    ∃ q : Path x x, p.Homotopic q ∧ ∃ y : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1), ∀ t : I, q t ≠ y := by
  let f : C(I, (EuclideanSpace ℝ (Fin 3))) := ⟨fun t => (p t : (EuclideanSpace ℝ (Fin 3))), continuous_subtype_val.comp p.continuous⟩
  have hnear : ∀ᶠ n in atTop, dist (bernsteinApproximation n f) f < 1 :=
    (Metric.tendsto_nhds.1 (bernsteinApproximation_uniform f)) 1 zero_lt_one
  obtain ⟨m, hm⟩ := eventually_atTop.1 hnear
  let n := m + 1
  let g := bernsteinApproximation n f
  have hclose (t : I) : dist (g t) (f t) < 1 :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (hm n (Nat.le_succ m))
  have g_zero : g 0 = (x : (EuclideanSpace ℝ (Fin 3))) := by simp [g, f, p.source]
  have g_one : g 1 = (x : (EuclideanSpace ℝ (Fin 3))) := by
    rw [show g 1 = f 1 from bernsteinApproximation.apply_one (by simp [n]) f]
    exact congrArg Subtype.val p.target
  let B (u : I × I) : (EuclideanSpace ℝ (Fin 3)) := f u.2 + (u.1 : ℝ) • (g u.2 - f u.2)
  have B_cont : Continuous B := by unfold B; fun_prop
  have B_ne (u : I × I) : B u ≠ 0 := by
    intro h
    have hneg : (u.1 : ℝ) • (g u.2 - f u.2) = -(f u.2) :=
      eq_neg_of_add_eq_zero_right h
    have hnorm : ‖(u.1 : ℝ) • (g u.2 - f u.2)‖ = 1 := by
      rw [hneg, norm_neg]
      exact norm_eq_of_mem_sphere (p u.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u.1.2.1, ← dist_eq_norm] at hnorm
    nlinarith [u.1.2.2, dist_nonneg (x := g u.2) (y := f u.2), hclose u.2]
  have g_ne (t : I) : g t ≠ 0 := by
    simpa [B] using B_ne (1, t)
  have g_radial_cont : Continuous (fun t => (‖(g t)‖⁻¹ • (g t))) :=
    radial_continuous.comp_continuous g.continuous (fun t => by simpa using g_ne t)
  let q : Path x x :=
    { toFun := fun t => ⟨(‖(g t)‖⁻¹ • (g t)), radial_mem _ (g_ne t)⟩
      continuous_toFun := g_radial_cont.subtype_mk _
      source' := Subtype.ext (by simpa [g_zero] using radial_fixed x)
      target' := Subtype.ext (by simpa [g_one] using radial_fixed x) }
  have B_radial_cont : Continuous (fun u => (‖(B u)‖⁻¹ • (B u))) :=
    radial_continuous.comp_continuous B_cont (fun u => by simpa using B_ne u)
  refine ⟨q, ⟨{
    toFun := fun u => ⟨(‖(B u)‖⁻¹ • (B u)), radial_mem _ (B_ne u)⟩
    continuous_toFun := B_radial_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simpa [B, f] using radial_fixed (p t))
    map_one_left := fun t => Subtype.ext (by simp [B, q])
    prop' := ?_ }⟩, ?_⟩
  · intro t u hu
    have h := (show u = 0 ∨ u = 1 by simpa using hu)
    rcases h with rfl | rfl
    · apply Subtype.ext
      simp [B, f, g_zero, p.source, radial_fixed x]
    · apply Subtype.ext
      simp [B, f, g_one, p.target, radial_fixed x]
  · obtain ⟨P, hP⟩ := bernstein_coord n f
    obtain ⟨y, hy⟩ := omits_point g g_ne P hP
    exact ⟨y, fun t he => hy t (congrArg Subtype.val he)⟩

private theorem punctured_simplyConnected (y : (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) :
    SimplyConnectedSpace ↥(({y} : Set (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1))ᶜ) := by
  let e := stereographic (norm_eq_of_mem_sphere y)
  have hs : e.source = ({y} : Set (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1))ᶜ :=
    stereographic_source (norm_eq_of_mem_sphere y)
  have ht : e.target = Set.univ := stereographic_target (norm_eq_of_mem_sphere y)
  let h := (Homeomorph.setCongr hs.symm).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
  have : SimplyConnectedSpace ↥((ℝ ∙ (y : (EuclideanSpace ℝ (Fin 3))))ᗮ) :=
    SimplyConnectedSpace.ofContractible _
  exact h.toHomotopyEquiv.simplyConnectedSpace

theorem sphere_simplyConnected : SimplyConnectedSpace (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) (0 : (EuclideanSpace ℝ (Fin 3))) zero_le_one), ?_⟩
  intro x p
  obtain ⟨q, hpq, y, hy⟩ := homotopic_omitting p
  have := punctured_simplyConnected y
  let x' : ↥(({y} : Set (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1))ᶜ) := ⟨x, by simpa [q.source] using hy 0⟩
  have hmem (t : I) : q t ∈ ({y} : Set (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1))ᶜ := by simpa using hy t
  let q' : Path x' x' :=
    { toFun := fun t => ⟨q t, hmem t⟩
      continuous_toFun := q.continuous.subtype_mk hmem
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q' (Path.refl x')
  let incl : C(↥(({y} : Set (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1))ᶜ), (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : q'.map incl.continuous = q := by ext t; rfl
  have hr : (Path.refl x').map incl.continuous = Path.refl x := by ext t; rfl
  refine hpq.trans ⟨?_⟩
  simpa only [hq, hr] using H.map incl

end OMA.SphereLoops

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R3

open AlgebraicTopology CategoryTheory Limits
open scoped ContinuousMap unitInterval

private theorem homotopy_homology_iso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    Nonempty ((((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) ≅
      (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of Y))) := by
  let F := (singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  refine ⟨⟨F.map f, F.map g, ?_, ?_⟩⟩
  · rw [← F.map_comp, ← F.map_id]
    obtain ⟨h⟩ := e.left_inv
    have hh : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) := h
    exact hh.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) 2
  · rw [← F.map_comp, ← F.map_id]
    obtain ⟨h⟩ := e.right_inv
    have hh : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of Y)) := h
    exact hh.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) 2

/-- A covering of a simply connected space by a path-connected space is injective: a path between
two points of a fibre projects to a loop, the loop is homotopic to the constant loop, and lifts of
homotopic paths from the same point end at the same point. -/
theorem injective_of_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] [SimplyConnectedSpace X] {p : E → X} (hp : IsCoveringMap p) :
    Function.Injective p := by
  intro e₀ e₁ h
  let γ : Path e₀ e₁ := PathConnectedSpace.somePath e₀ e₁
  let δ : Path (p e₀) (p e₀) := (γ.map hp.continuous).cast rfl h
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic δ (Path.refl (p e₀))
  have h₀ : δ.toContinuousMap 0 = p e₀ := δ.source
  have h₁ : (Path.refl (p e₀)).toContinuousMap 0 = p e₀ := rfl
  have key := hp.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ e₀ h₀ h₁
  have hl₀ : γ.toContinuousMap = hp.liftPath δ.toContinuousMap e₀ h₀ := by
    rw [hp.eq_liftPath_iff']
    exact ⟨rfl, γ.source⟩
  have hl₁ : ContinuousMap.const I e₀ = hp.liftPath (Path.refl (p e₀)).toContinuousMap e₀ h₁ := by
    rw [hp.eq_liftPath_iff']
    exact ⟨rfl, rfl⟩
  rw [← hl₀, ← hl₁] at key
  simpa using key.symm

/-- The two-sphere has nonzero integral homology in degree two (the proved step `R1.H1`). -/
def H1 : Prop :=
  ¬ IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))

/-- The top integral homology of a connected noncompact surface vanishes (the proved step `R1.H2`). -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [ConnectedSpace M], ¬ CompactSpace M →
    IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M))

/-- Every closed surface is the sphere or a one-vertex polygon whose `2k` sides are glued in
pairs along a word `w` in `k ≥ 1` letters (normal form of the classification of surfaces). -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M] [ConnectedSpace M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (k : ℕ) (w : List (Fin k × Bool)), 0 < k ∧ w.length = 2 * k ∧ (∀ g : Fin k, ∃ e ∈ w, e.1 = g) ∧
      ∃ q : ↥(Metric.closedBall (0 : ℂ) 1) → M, Continuous q ∧ Topology.IsQuotientMap q ∧
        (∀ x y, q x = q y ↔ Relation.EqvGen (fun x y : ↥(Metric.closedBall (0 : ℂ) 1) => x = y ∨
          ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
            (w.get ⟨i, hi⟩).1 = (w.get ⟨j, hj⟩).1 ∧
            (x : ℂ) = Complex.exp ((2 * Real.pi * (((i : ℝ) + t) / w.length) : ℝ) * Complex.I) ∧
            (y : ℂ) = Complex.exp ((2 * Real.pi * (((j : ℝ) +
              (if (w.get ⟨i, hi⟩).2 = (w.get ⟨j, hj⟩).2 then t else 1 - t)) / w.length) : ℝ) *
                Complex.I)) x y) ∧
        (∀ (i : ℕ) (x y : ↥(Metric.closedBall (0 : ℂ) 1)), i ≤ w.length →
          (x : ℂ) = Complex.exp ((2 * Real.pi * ((i : ℝ) / w.length) : ℝ) * Complex.I) →
          (y : ℂ) = 1 → q x = q y)

/-- A one-vertex polygon space with an even word in `k ≥ 1` letters has a connected
double cover: the cover of the homomorphism sending every letter to the generator of `ℤ/2`,
which kills the even relator. Its total space is two copies of the disc glued along the sides. -/
def H4 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (k : ℕ) (w : List (Fin k × Bool)),
    0 < k → w.length = 2 * k → (∀ g : Fin k, ∃ e ∈ w, e.1 = g) →
    ∀ q : ↥(Metric.closedBall (0 : ℂ) 1) → Y, Continuous q → Topology.IsQuotientMap q →
      (∀ x y, q x = q y ↔ Relation.EqvGen (fun x y : ↥(Metric.closedBall (0 : ℂ) 1) => x = y ∨
          ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
            (w.get ⟨i, hi⟩).1 = (w.get ⟨j, hj⟩).1 ∧
            (x : ℂ) = Complex.exp ((2 * Real.pi * (((i : ℝ) + t) / w.length) : ℝ) * Complex.I) ∧
            (y : ℂ) = Complex.exp ((2 * Real.pi * (((j : ℝ) +
              (if (w.get ⟨i, hi⟩).2 = (w.get ⟨j, hj⟩).2 then t else 1 - t)) / w.length) : ℝ) *
                Complex.I)) x y) →
      (∀ (i : ℕ) (x y : ↥(Metric.closedBall (0 : ℂ) 1)), i ≤ w.length →
          (x : ℂ) = Complex.exp ((2 * Real.pi * ((i : ℝ) / w.length) : ℝ) * Complex.I) →
          (y : ℂ) = 1 → q x = q y) →
      ∃ (E : Type) (_ : TopologicalSpace E) (p : E → Y),
        IsCoveringMap p ∧ PathConnectedSpace E ∧ ¬ Function.Injective p

theorem main : H1 → H2 → H3 → H4 →
    type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_two := by
  intro hSphere hVanishing hPoly hCover M _ _ _ e
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    OMA.SphereLoops.sphere_simplyConnected
  have : SimplyConnectedSpace M := e.simplyConnectedSpace
  have : CompactSpace M := by
    by_contra h
    have hZero := hVanishing M h
    obtain ⟨iso⟩ := homotopy_homology_iso e
    exact hSphere (hZero.of_iso iso.symm)
  rcases hPoly M with hS | ⟨k, w, hk, hw, hall, q, hq, hqq, hfib, hvert⟩
  · exact hS
  · obtain ⟨E, _, p, hp, hE, hni⟩ := hCover M k w hk hw hall q hq hqq hfib hvert
    exact (hni (injective_of_isCoveringMap hp)).elim

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R3
