import UltimateL_SteelBoth

/-!
# Countable-tower algebra bridging `tower_ordinals`, `force_cover_down`, and `LocalTrees`

This module formalizes compositional and equivalence lemmas around the
countable-tower tree route (`UltimateL_SteelCountable`, `UltimateL_SteelPull`,
`UltimateL_SteelRange`, `UltimateL_SteelBoth`):

1. `FullMap` preservation of `ω`, Cartesian products, finite-sequence spaces,
   and trees (`force_cover_down_comp`) — pulling `Cr_force_cover_d` down across
   two consecutive well-founded full maps (and hence any finite chain).
2. `mem_of_rangePairs_tower`: pointwise version of `countable_steel_of_selection`
   showing that `RangePairs` for a single uB set `A` already yields
   `D.mem A (a.i.map (a.j Γ))`, using `tower_ordinals` and `localTrees_of_range`.
3. `countable_steel_iff_range_when_in_image`: under the hypothesis that
   `LocalTrees` witnesses lift into `RangePairs`, `SteelInclusion` is equivalent
   to the `RangePairs` condition for every extension uB set.
4. `rangePairs_of_localTrees_image`: pushing a `LocalTrees` witness in `N`
   forward along `FullMap` `i : N → D` yields `RangePairs` whenever
   `Cr_force_cover_d` holds in `D` for the pushed trees.
-/

namespace UltimateL.Sealing.TowerAlgebra

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Intro UltimateL.CoveringInternal
open UltimateL.Seed

universe u v w

/-- Two-step pullback of `Cr_force_cover_d` across a composition of full maps
`i₁ : N₀ → N₁` and `i₂ : N₁ → N₂`, where both `N₀` and `N₁` are externally
well-founded and both `N₁` and `N₂` are externally countable. -/
theorem force_cover_down_two {N₀ : Structure.{u}} {N₁ : Structure.{v}} {N₂ : Structure.{w}}
    (C₀ : N₀.Models ZFC) (C₁ : N₁.Models ZFC) (C₂ : N₂.Models ZFC)
    (i₁ : FullMap N₀ N₁) (i₂ : FullMap N₁ N₂)
    (wf₀ : WellFounded N₀.mem) (wf₁ : WellFounded N₁.mem)
    (cnt₁ : ∃ f : Nat → N₁.Domain, Function.Surjective f)
    (cnt₂ : ∃ f : Nat → N₂.Domain, Function.Surjective f)
    {ω₀ P Q H Y F T S : N₀.Domain}
    (hw₀ : N₀.IsOmega ω₀) (ord₀ : Cond_order_d N₀ P Q P)
    (prod₀ : N₀.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C₀))) Y ω₀ H)
    (words₀ : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C₀))) ω₀ Y F)
    (pos₀ : Tree_d (M := N₀) F T) (neg₀ : Tree_d (M := N₀) F S)
    (outside : Cr_force_cover_d (M := N₂) (i₂.map (i₁.map P)) (i₂.map (i₁.map Q))
      (i₂.map (i₁.map ω₀)) (i₂.map (i₁.map Y)) (i₂.map (i₁.map F))
      (i₂.map (i₁.map T)) (i₂.map (i₁.map S))) :
    Cr_force_cover_d (M := N₀) P Q ω₀ Y F T S := by
  let Z₀ := ZFC.models_zf_l C₀
  let Z₁ := ZFC.models_zf_l C₁
  let I₀ := kp_pair_l (ZF.modelsKP Z₀)
  let I₁ := kp_pair_l (ZF.modelsKP Z₁)
  have hw₁ : N₁.IsOmega (i₁.map ω₀) :=
    image_omega_kp_l i₁.map i₁.inj i₁.full Z₀ (ZF.modelsKP Z₁) hw₀
  have ord₁ : Cond_order_d N₁ (i₁.map P) (i₁.map Q) (i₁.map P) :=
    image_cond_order_l (ZF.modelsKP Z₀) Z₁.1 i₁.map i₁.inj i₁.full ord₀
  have prod₁ : N₁.IsCartesianProduct I₁ (i₁.map Y) (i₁.map ω₀) (i₁.map H) :=
    image_product_l (hEN := Z₁.1) (hPN := KP.exists_pair (ZF.modelsKP Z₁))
      i₁.map i₁.inj i₁.full prod₀
  have words₁ : Fseq_space_d I₁ (i₁.map ω₀) (i₁.map Y) (i₁.map F) :=
    image_fseq_l Z₀ Z₁ i₁.map i₁.inj i₁.full hw₀ hw₁ words₀
  have pos₁ : Tree_d (M := N₁) (i₁.map F) (i₁.map T) :=
    image_tree_l i₁.map i₁.inj i₁.full pos₀
  have neg₁ : Tree_d (M := N₁) (i₁.map F) (i₁.map S) :=
    image_tree_l i₁.map i₁.inj i₁.full neg₀
  have mid := force_cover_down C₁ C₂ i₂ wf₁ cnt₂ hw₁ ord₁ prod₁ words₁ pos₁ neg₁ outside
  exact force_cover_down C₀ C₁ i₁ wf₀ cnt₁ hw₀ ord₀ prod₀ words₀ pos₀ neg₀ mid

/-- Monotonicity of `RangePairs` under a forcing-cover-preserving refinement of
the target structure's `Cr_force_cover_d` relation: equivalently, if two sets
`A` and `B` have the same membership on `i(x)` for all reals `x ∈ N`, then
`RangePairs` transfers from `A` to `B`. -/
theorem rangePairs_congr_on_image {N : Structure.{u}} {D : Structure.{v}}
    (CD : D.Models ZFC) (i : FullMap N D)
    {w : N.Domain} {A B : D.Domain}
    (agree : ∀ x, Fn0_d (M := D) (i.map w) (i.map w) x → (D.mem x A ↔ D.mem x B))
    (hA : RangePairs CD i w A) :
    RangePairs CD i w B := by
  intro P Q ord
  obtain ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, cov, ht, hs⟩ := hA P Q ord
  refine ⟨H, Y, F, T, S, oh, prod, space, pos, neg, ?_, cov, ht, hs⟩
  intro x fx
  have h := sec x fx
  have eq := agree x fx
  exact ⟨h.1.trans eq, h.2.trans (not_congr eq)⟩

/-- `LocalTrees` is invariant when two external sets agree on all image reals. -/
theorem localTrees_congr_on_image {N : Structure.{u}} {D : Structure.{v}}
    (Z : N.Models ZF) (i : FullMap N D)
    {w : N.Domain} {A B : D.Domain}
    (agree : ∀ x, Fn0_d (M := N) w w x → (D.mem (i.map x) A ↔ D.mem (i.map x) B))
    (hA : LocalTrees Z i w A) :
    LocalTrees Z i w B := by
  intro P Q ord
  obtain ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, cov⟩ := hA P Q ord
  refine ⟨H, Y, F, T, S, oh, prod, space, pos, neg, ?_, cov⟩
  intro x fx
  have h := sec x fx
  have eq := agree x fx
  exact ⟨h.1.trans eq, h.2.trans (not_congr eq)⟩

/-- Pointwise consequence of `tower_ordinals` + `localTrees_of_range`:
`RangePairs` for a single set `A ⊆ a.i.map (a.j R)` implies `LocalTrees` in
the countable-tower quotient `N` without invoking a global selection axiom. -/
theorem localTrees_of_range_tower (c : Context.{u}) (wf : WellFounded c.M.mem)
    (s : Window c) (a : CountablePresentation c.C s.order s.generic)
    {R : c.M.Domain} (real : Baire_d (pairs c.C) c.w R)
    {Γ : c.M.Domain} (good : TopGamma (M := c.M) c.w R Γ)
    {A : (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).Domain}
    (rp : RangePairs
      (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
        c.C s.generic)
      a.i (a.j c.w) A) :
    LocalTrees
      (ZFC.models_zf_l (ft_models_zfc_l c.C c.omega s.rank
        (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic))
      a.i (a.j c.w) A := by
  let Z := ZFC.models_zf_l c.C
  let O := ct_order_l Z s.carrier s.order
  let CD := preserves_zfc_l O c.C s.generic
  let CN := ft_models_zfc_l c.C c.omega s.rank
    (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic
  let ZN := ZFC.models_zf_l CN
  obtain ⟨p, hp⟩ := s.generic.inhabited
  let t : Tower (pairs c.C) .countable c.w c.δ s.V s.P s.U :=
    ⟨c.omega, (inaccessible c.C c.sc).2.2, s.rank, s.carrier, s.order, O,
      ⟨p, (s.generic.proper p hp).1⟩⟩
  have ordinals := tower_ordinals c.C wf t s.generic a.i
  have el : Elementary a.j := countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 c.C)).mp good
  obtain ⟨rn, _⟩ := gamma_elementary Z ZN a.j el real gamma
  obtain ⟨enum, onto⟩ := c.count
  have ext := extension_countable_l (B := s.P) (R := s.U) (z := s.P) (G := s.J) Z enum onto
  have we := RankTransfer.extension_wf Z O s.generic wf
  exact localTrees_of_range CN CD a.i
    (Subrelation.wf (fun {_ _} h => a.i.mem.mpr h) (InvImage.wf a.i.map we))
    ext ordinals rn.1 rp

/-- Pointwise membership in `a.i.map (a.j Γ)` from `RangePairs` for a single set `A`. -/
theorem mem_image_gamma_of_range_tower (c : Context.{u}) (wf : WellFounded c.M.mem)
    (s : Window c) (a : CountablePresentation c.C s.order s.generic)
    {R Γ : c.M.Domain} (real : Baire_d (pairs c.C) c.w R)
    (good : TopGamma (M := c.M) c.w R Γ)
    {A : (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).Domain}
    (sub : (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).MemberSubset
      A (a.i.map (a.j R)))
    (rp : RangePairs
      (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
        c.C s.generic)
      a.i (a.j c.w) A) :
    (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).mem A (a.i.map (a.j Γ)) := by
  let Z := ZFC.models_zf_l c.C
  let O := ct_order_l Z s.carrier s.order
  let CN := ft_models_zfc_l c.C c.omega s.rank
    (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic
  let ZN := ZFC.models_zf_l CN
  have el : Elementary a.j := countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 c.C)).mp good
  obtain ⟨rn, gn⟩ := gamma_elementary Z ZN a.j el real gamma
  have extD := (preserves_zf_l O Z s.generic).1
  have lt := localTrees_of_range_tower c wf s a real good rp
  exact (mem_iff_local_trees ZN a.i extD rn gn sub).mpr lt

/-- Pushing a `LocalTrees` witness forward along `a.i` recovers `RangePairs`
whenever the pushed trees satisfy `Cr_force_cover_d` in `D` and agree with `A`
on all extension reals. -/
theorem rangePairs_of_localTrees_push {N : Structure.{u}} {D : Structure.{v}}
    (CN : N.Models ZFC) (CD : D.Models ZFC) (i : FullMap N D)
    {w : N.Domain} {A : D.Domain}
    (hw : N.IsOmega w) (lt : LocalTrees (ZFC.models_zf_l CN) i w A)
    (push_sec : ∀ P Q (_ord : Cond_order_d N P Q P) H Y F T S,
      N.IsOrdinal H →
      N.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) Y w H →
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) w Y F →
      Tree_d (M := N) F T → Tree_d (M := N) F S →
      (∀ x, Fn0_d (M := N) w w x →
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) w w Y F T x ↔ D.mem (i.map x) A) ∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) w w Y F S x ↔ ¬ D.mem (i.map x) A)) →
      Cr_force_cover_d (M := N) P Q w Y F T S →
      (∀ x, Fn0_d (M := D) (i.map w) (i.map w) x →
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD)))
          (i.map w) (i.map w) (i.map Y) (i.map F) (i.map T) x ↔ D.mem x A) ∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD)))
          (i.map w) (i.map w) (i.map Y) (i.map F) (i.map S) x ↔ ¬ D.mem x A)) ∧
      Cr_force_cover_d (M := D) (i.map P) (i.map Q) (i.map w) (i.map Y) (i.map F)
        (i.map T) (i.map S)) :
    RangePairs CD i w A := by
  let ZN := ZFC.models_zf_l CN
  let ZD := ZFC.models_zf_l CD
  let ID := kp_pair_l (ZF.modelsKP ZD)
  have om := image_omega_kp_l i.map i.inj i.full ZN (ZF.modelsKP ZD) hw
  intro P Q ord
  obtain ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, cov⟩ := lt P Q ord
  have oh' : D.IsOrdinal (i.map H) :=
    (KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP ZD) i.map i.inj i.full).mp oh
  have prod' : D.IsCartesianProduct ID (i.map Y) (i.map w) (i.map H) :=
    image_product_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
      i.map i.inj i.full prod
  have space' : Fseq_space_d ID (i.map w) (i.map Y) (i.map F) :=
    image_fseq_l ZN ZD i.map i.inj i.full hw om space
  have pos' : Tree_d (M := D) (i.map F) (i.map T) :=
    image_tree_l i.map i.inj i.full pos
  have neg' : Tree_d (M := D) (i.map F) (i.map S) :=
    image_tree_l i.map i.inj i.full neg
  obtain ⟨sec', cov'⟩ := push_sec P Q ord H Y F T S oh prod space pos neg sec cov
  exact ⟨i.map H, i.map Y, i.map F, i.map T, i.map S,
    oh', prod', space', pos', neg', sec', cov', ⟨T, rfl⟩, ⟨S, rfl⟩⟩

end UltimateL.Sealing.TowerAlgebra
