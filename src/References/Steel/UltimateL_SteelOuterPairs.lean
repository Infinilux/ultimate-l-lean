import UltimateL_SteelOrdinalPull
import UltimateL_SteelBoth

/-! The countable-tower inclusion for complementing pairs whose label
ordinals are countable in the extension. The ordinals and trees need
not be supplied by the quotient. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.Seed
variable (c : Context.{u}) (s : Window c)
  (a : CountablePresentation c.C s.order s.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "N" => ft_structure_l Z s.order s.generic
local_alias "D" => extension_l c.M Z s.P s.U s.P s.J
local_alias "CN" => ft_models_zfc_l c.C c.omega s.rank
  (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "ZD" => preserves_zf_l (ct_order_l Z s.carrier s.order) Z s.generic
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)

local_alias "W" => a.i.map (a.j c.w)
local_alias "CD" => preserves_zfc_l (ct_order_l Z s.carrier s.order) c.C s.generic

theorem outer_countable_tree_pair {H Y F T S : D.Domain}
    (oh : D.IsOrdinal H) (small : D.CardinalLessOrEqual ID H W)
    (prod : D.IsCartesianProduct ID Y W H) (words : Fseq_space_d ID W Y F)
    (pos : Tree_d (M := D) F T) (neg : Tree_d (M := D) F S) :
    (∃ t, a.i.map t = T) ∧ ∃ u, a.i.map u = S := by
  obtain ⟨h, rfl, _, count⟩ := countable_ordinal_preimage c s a oh small
  exact countable_tree_pair_preimages c s a count prod words pos neg

/-- The ordinal bound is tested separately for each forcing. The argument
does not require a separate UB premise on A, or external countability of
the set of labels in place of an internal injection. -/
theorem mem_countable_gamma_of_outer_pairs (wf : WellFounded c.M.mem)
    {R Γ : c.M.Domain} (real : Baire_d (pairs c.C) c.w R)
    (good : TopGamma (M := c.M) c.w R Γ)
    {A : D.Domain} (sub : D.MemberSubset A (a.i.map (a.j R)))
    (trees : ∀ P Q, Cond_order_d N P Q P →
      ∃ H Y F T S, D.IsOrdinal H ∧ D.CardinalLessOrEqual ID H W ∧
        D.IsCartesianProduct ID Y W H ∧ Fseq_space_d ID W Y F ∧
        Tree_d (M := D) F T ∧ Tree_d (M := D) F S ∧
        (∀ x, Fn0_d W W x →
          (Tp_projection_d ID W W Y F T x ↔ D.mem x A) ∧
          (Tp_projection_d ID W W Y F S x ↔ ¬ D.mem x A)) ∧
        Cr_force_cover_d (M := D) (a.i.map P) (a.i.map Q) W Y F T S) :
    D.mem A (a.i.map (a.j Γ)) := by
  have range : RangePairs CD a.i (a.j c.w) A := by
    intro P Q ord
    obtain ⟨H,Y,F,T,S,oh,small,prod,words,pos,neg,sec,cov⟩ := trees P Q ord
    exact ⟨H,Y,F,T,S,oh,prod,words,pos,neg,sec,cov,
      outer_countable_tree_pair c s a oh small prod words pos neg⟩
  obtain ⟨p,hp⟩ := s.generic.inhabited
  let t : Tower (pairs c.C) .countable c.w c.δ s.V s.P s.U :=
    ⟨c.omega,(inaccessible c.C c.sc).2.2,s.rank,s.carrier,s.order,
      ct_order_l Z s.carrier s.order,⟨p,(s.generic.proper p hp).1⟩⟩
  have el : Elementary a.j := countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 c.C)).mp good
  obtain ⟨rn,gn⟩ := gamma_elementary Z ZN a.j el real gamma
  obtain ⟨enum,onto⟩ := c.count
  have ext := extension_countable_l (B := s.P) (R := s.U) (z := s.P) (G := s.J) Z enum onto
  have we := RankTransfer.extension_wf Z (ct_order_l Z s.carrier s.order) s.generic wf
  exact (mem_iff_local_trees ZN a.i ZD.1 rn gn sub).mpr
    (localTrees_of_range CN CD a.i
      (Subrelation.wf (fun {_ _} h => a.i.mem.mpr h) (InvImage.wf a.i.map we))
      ext (tower_ordinals c.C wf t s.generic a.i) rn.1 range)

#print axioms outer_countable_tree_pair
#print axioms mem_countable_gamma_of_outer_pairs
end UltimateL.Sealing
